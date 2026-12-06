// Deterministic two-phase Rubik's Cube solver, written from first principles.
//
// One program answers all 10 cubes of a set in a single run. For each cube it
// searches for a short solution in the half-turn metric with a Kociemba
// two-phase search: phase 1 drives the cube into the subgroup G1 (all corners
// and edges oriented, middle-slice edges in their slice) with IDA* over the
// twist / flip / slice coordinates, phase 2 solves inside G1 with IDA* over
// corner permutation / UD-edge permutation / slice permutation. Pruning tables
// are built once at startup by breadth-first search, deterministically.
//
// The search is bounded by a FIXED node budget per cube, never by the clock,
// so two runs write byte-identical outputs. No randomness, no wall clock, no
// environment input is used anywhere in the search.
//
// Cube model: cubie form (cp/co 8 corners, ep/eo 12 edges). Facelet order and
// the six quarter turns follow the kit's cube spec (Kociemba order U,R,F,D,L,B).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cube spec: facelet order, corner/edge facelets, the six quarter turns.
// ---------------------------------------------------------------------------

const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAMES.push(FACES[f] + ['', '2', "'"][p]);

// Facelet indices (9 per face, row-major) of each corner / edge position.
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six face quarter turns as cubie moves. cp[i] is the corner that moves
// into position i, co[i] its twist there; likewise ep/eo for the edges.
const BASIC_CP = [[3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7], [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6]];
const BASIC_CO = [[0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1]];
const BASIC_EP = [[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7]];
const BASIC_EO = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]];

// ---------------------------------------------------------------------------
// Small combinatorics helpers.
// ---------------------------------------------------------------------------

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK[n] = [];
  for (let k = 0; k <= 12; k++) {
    if (k === 0 || k === n) CNK[n][k] = 1;
    else if (k > n) CNK[n][k] = 0;
    else CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
  }
}

// Factorial (Lehmer) index of a permutation p[0..n-1] of 0..n-1.
function permIndex(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    const v = p[i];
    for (let j = i + 1; j < n; j++) if (p[j] < v) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}

// Same, over p[st..st+n-1].
function permAt(p, st, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    const v = p[st + i];
    for (let j = i + 1; j < n; j++) if (p[st + j] < v) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}

function permFromIndex(idx, n, out) {
  const rem = new Array(n);
  for (let i = 0; i < n; i++) rem[i] = i;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = rem[q];
    rem.splice(q, 1);
  }
  return out;
}

// Coordinate of the subset {0..g-1} inside a permutation of 0..n-1:
// which positions hold them (combination) and in what order (permutation).
// Range: C(n,g) * g!.
function groupIndex(p, n, g) {
  let ci = 0;
  let k = 0;
  const ord = new Array(g);
  for (let i = 0; i < n; i++) {
    if (p[i] < g) { ci += CNK[i][k + 1]; ord[k++] = p[i]; }
  }
  return ci * FACT[g] + permIndex(ord, g);
}

function groupAt(p, st, n, g) {
  let ci = 0;
  let k = 0;
  const ord = new Array(g);
  for (let i = 0; i < n; i++) {
    if (p[st + i] < g) { ci += CNK[i][k + 1]; ord[k++] = p[st + i]; }
  }
  return ci * FACT[g] + permIndex(ord, g);
}

// Inverse of groupIndex: a permutation of 0..n-1 whose subset {0..g-1} sits
// as the coordinate says; the other values fill the rest in order.
function groupFromIndex(idx, n, g, out) {
  const pi = idx % FACT[g];
  const ci = (idx / FACT[g]) | 0;
  const ord = new Array(g);
  permFromIndex(pi, g, ord);
  const pos = new Array(g);
  let rem = ci;
  for (let k = g - 1; k >= 0; k--) {
    let nn = k;
    while (nn + 1 < n && CNK[nn + 1][k + 1] <= rem) nn++;
    pos[k] = nn;
    rem -= CNK[nn][k + 1];
  }
  const isG = new Array(n).fill(false);
  for (let k = 0; k < g; k++) { isG[pos[k]] = true; out[pos[k]] = ord[k]; }
  let v = g;
  for (let i = 0; i < n; i++) if (!isG[i]) out[i] = v++;
  return out;
}

// Corner twist: base-3 number of co[0..6] (co[7] is forced by the sum).
function twistIndex(co) {
  let idx = 0;
  for (let i = 0; i < 7; i++) idx = idx * 3 + co[i];
  return idx;
}
function twistFromIndex(idx, co) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = idx % 3; s += co[i]; idx = (idx / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}

// Edge flip: base-2 number of eo[0..10] (eo[11] is forced by parity).
function flipIndex(eo) {
  let idx = 0;
  for (let i = 0; i < 11; i++) idx = idx * 2 + eo[i];
  return idx;
}
function flipFromIndex(idx, eo) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = idx & 1; s += eo[i]; idx >>= 1; }
  eo[11] = s & 1;
  return eo;
}

// Slice coordinate: which 4 of the 12 edge positions hold the slice edges
// FR, FL, BL, BR (values 8..11) and in what order. Range: C(12,4) * 4! = 11880.
// The combination index is reversed (494 - ci) so that the solved cube, whose
// slice edges sit at the last four positions, has coordinate 0.
function sliceIndex(ep) {
  let ci = 0;
  let k = 0;
  const ord = new Array(4);
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) { ci += CNK[i][k + 1]; ord[k++] = ep[i] - 8; }
  }
  return (494 - ci) * 24 + permIndex(ord, 4);
}
function sliceFromIndex(idx, ep) {
  const pi = idx % 24;
  const ci = 494 - ((idx / 24) | 0);
  const ord = new Array(4);
  permFromIndex(pi, 4, ord);
  const pos = new Array(4);
  let rem = ci;
  for (let k = 3; k >= 0; k--) {
    let nn = k;
    while (nn + 1 < 12 && CNK[nn + 1][k + 1] <= rem) nn++;
    pos[k] = nn;
    rem -= CNK[nn][k + 1];
  }
  const isS = new Array(12).fill(false);
  for (let k = 0; k < 4; k++) { isS[pos[k]] = true; ep[pos[k]] = 8 + ord[k]; }
  let v = 0;
  for (let i = 0; i < 12; i++) if (!isS[i]) ep[i] = v++;
  return ep;
}

// Slice permutation inside G1: order of the slice edges at positions 8..11.
function slicePermAt(ep) {
  let idx = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    const v = ep[8 + i];
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < v) c++;
    idx += c * FACT[3 - i];
  }
  return idx;
}

// ---------------------------------------------------------------------------
// The 18 moves (face x power) as cubie moves, composed from the quarter turns.
// Applying move m to a cube C gives C' with C'.cp[i] = C.cp[M.cp[i]] and
// C'.co[i] = (C.co[M.cp[i]] + M.co[i]) % 3, likewise for the edges.
// ---------------------------------------------------------------------------

const MV_CP = new Uint8Array(18 * 8);
const MV_CO = new Uint8Array(18 * 8);
const MV_EP = new Uint8Array(18 * 12);
const MV_EO = new Uint8Array(18 * 12);
{
  const mk = (cp, co, ep, eo) => ({ cp: cp.slice(), co: co.slice(), ep: ep.slice(), eo: eo.slice() });
  const compose = (A, B) => { // A then B
    const cp = new Array(8);
    const co = new Array(8);
    const ep = new Array(12);
    const eo = new Array(12);
    for (let i = 0; i < 8; i++) { cp[i] = A.cp[B.cp[i]]; co[i] = (A.co[B.cp[i]] + B.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { ep[i] = A.ep[B.ep[i]]; eo[i] = (A.eo[B.ep[i]] + B.eo[i]) % 2; }
    return { cp, co, ep, eo };
  };
  const put = (m, M) => {
    for (let i = 0; i < 8; i++) { MV_CP[m * 8 + i] = M.cp[i]; MV_CO[m * 8 + i] = M.co[i]; }
    for (let i = 0; i < 12; i++) { MV_EP[m * 12 + i] = M.ep[i]; MV_EO[m * 12 + i] = M.eo[i]; }
  };
  for (let f = 0; f < 6; f++) {
    const q = mk(BASIC_CP[f], BASIC_CO[f], BASIC_EP[f], BASIC_EO[f]);
    const h = compose(q, q);
    const c = compose(q, h);
    put(f * 3 + 0, q);
    put(f * 3 + 1, h);
    put(f * 3 + 2, c);
  }
}
const INV = new Uint8Array(18);
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) INV[f * 3 + p] = f * 3 + (2 - p);

// Moves that stay inside G1 (orientation- and slice-preserving):
// U, U2, U', D, D2, D', R2, L2, F2, B2.
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// ---------------------------------------------------------------------------
// Coordinate move tables, built once by decoding a coordinate, applying a
// move to its representative cube and encoding the result.
// ---------------------------------------------------------------------------

const twM = new Uint16Array(2187 * 18);
const flM = new Uint16Array(2048 * 18);
const slM = new Uint16Array(11880 * 18);
{
  const co = new Array(8);
  const co2 = new Array(8);
  for (let t = 0; t < 2187; t++) {
    twistFromIndex(t, co);
    for (let m = 0; m < 18; m++) {
      const b = m * 8;
      for (let i = 0; i < 8; i++) co2[i] = (co[MV_CP[b + i]] + MV_CO[b + i]) % 3;
      twM[t * 18 + m] = twistIndex(co2);
    }
  }
  const eo = new Array(12);
  const eo2 = new Array(12);
  for (let t = 0; t < 2048; t++) {
    flipFromIndex(t, eo);
    for (let m = 0; m < 18; m++) {
      const b = m * 12;
      for (let i = 0; i < 12; i++) eo2[i] = (eo[MV_EP[b + i]] + MV_EO[b + i]) % 2;
      flM[t * 18 + m] = flipIndex(eo2);
    }
  }
  const ep = new Array(12);
  const ep2 = new Array(12);
  for (let t = 0; t < 11880; t++) {
    sliceFromIndex(t, ep);
    for (let m = 0; m < 18; m++) {
      const b = m * 12;
      for (let i = 0; i < 12; i++) ep2[i] = ep[MV_EP[b + i]];
      slM[t * 18 + m] = sliceIndex(ep2);
    }
  }
}

// Phase-2 move tables (G1 moves only): corner permutation (40320), UD-edge
// permutation (40320), slice permutation (24), U-corner group (1680) and
// U-edge group (1680). The group coordinates track which of the four U
// corners / U edges sit where, and in what order.
const cM10 = new Uint16Array(40320 * 10);
const eM10 = new Uint16Array(40320 * 10);
const sM10 = new Uint16Array(24 * 10);
const aM10 = new Uint16Array(1680 * 10);
const bM10 = new Uint16Array(1680 * 10);
{
  const cp = new Array(8);
  const cp2 = new Array(8);
  for (let t = 0; t < 40320; t++) {
    permFromIndex(t, 8, cp);
    for (let k = 0; k < 10; k++) {
      const b = G1[k] * 8;
      for (let i = 0; i < 8; i++) cp2[i] = cp[MV_CP[b + i]];
      cM10[t * 10 + k] = permIndex(cp2, 8);
    }
  }
  const ep = new Array(8);
  const ep2 = new Array(8);
  for (let t = 0; t < 40320; t++) {
    permFromIndex(t, 8, ep);
    for (let k = 0; k < 10; k++) {
      const b = G1[k] * 12;
      for (let i = 0; i < 8; i++) ep2[i] = ep[MV_EP[b + i]];
      eM10[t * 10 + k] = permIndex(ep2, 8);
    }
  }
  const sp = new Array(4);
  const sp2 = new Array(4);
  for (let t = 0; t < 24; t++) {
    permFromIndex(t, 4, sp);
    for (let k = 0; k < 10; k++) {
      const b = G1[k] * 12;
      for (let j = 0; j < 4; j++) sp2[j] = sp[MV_EP[b + 8 + j] - 8];
      sM10[t * 10 + k] = permIndex(sp2, 4);
    }
  }
  const ca = new Array(8);
  const ca2 = new Array(8);
  for (let t = 0; t < 1680; t++) {
    groupFromIndex(t, 8, 4, ca);
    for (let k = 0; k < 10; k++) {
      const b = G1[k] * 8;
      for (let i = 0; i < 8; i++) ca2[i] = ca[MV_CP[b + i]];
      aM10[t * 10 + k] = groupIndex(ca2, 8, 4);
    }
  }
  const eb = new Array(8);
  const eb2 = new Array(8);
  for (let t = 0; t < 1680; t++) {
    groupFromIndex(t, 8, 4, eb);
    for (let k = 0; k < 10; k++) {
      const b = G1[k] * 12;
      for (let i = 0; i < 8; i++) eb2[i] = eb[MV_EP[b + i]];
      bM10[t * 10 + k] = groupIndex(eb2, 8, 4);
    }
  }
}

// ---------------------------------------------------------------------------
// Pruning tables: exact distances in a coordinate subspace, by BFS.
// ---------------------------------------------------------------------------

function bfsFlat(mv, nMoves, size) {
  const tab = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  tab[0] = 0;
  q[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = tab[s] + 1;
    const base = s * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = mv[base + m];
      if (tab[ns] === 255) { tab[ns] = d; q[tail++] = ns; }
    }
  }
  return tab;
}

function bfsPair(mvA, mvB, sizeA, sizeB, nMoves) {
  const size = sizeA * sizeB;
  const tab = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  tab[0] = 0;
  q[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = tab[s] + 1;
    const a = (s / sizeB) | 0;
    const b = s % sizeB;
    const ab = a * nMoves;
    const bb = b * nMoves;
    for (let k = 0; k < nMoves; k++) {
      const ns = mvA[ab + k] * sizeB + mvB[bb + k];
      if (tab[ns] === 255) { tab[ns] = d; q[tail++] = ns; }
    }
  }
  return tab;
}

const slicePrun = bfsFlat(slM, 18, 11880);
// Combined twist+flip distance: much stronger than either alone.
const twFlPrun = (() => {
  const size = 2187 * 2048;
  const tab = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  tab[0] = 0;
  q[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = tab[s] + 1;
    const tw = (s / 2048) | 0;
    const fl = s & 2047;
    const tb = tw * 18;
    const fb = fl * 18;
    for (let m = 0; m < 18; m++) {
      const ns = twM[tb + m] * 2048 + flM[fb + m];
      if (tab[ns] === 255) { tab[ns] = d; q[tail++] = ns; }
    }
  }
  return tab;
})();
// Phase-2 combined distances: corner x slice, edge x slice, U-group x U-group.
const csPrun = bfsPair(cM10, sM10, 40320, 24, 10);
const esPrun = bfsPair(eM10, sM10, 40320, 24, 10);
const udPrun = bfsPair(aM10, bM10, 1680, 1680, 10);

// ---------------------------------------------------------------------------
// Facelet string -> cubie cube (and back, for validation).
// ---------------------------------------------------------------------------

function toFacelets(cp, co, ep, eo) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + co[i]) % 3]] = CORNER_COLOR[cp[i]][n];
  }
  for (let i = 0; i < 12; i++) {
    for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + eo[i]) % 2]] = EDGE_COLOR[ep[i]][n];
  }
  return out.join('');
}

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Int8Array(8);
  const co = new Int8Array(8);
  const ep = new Int8Array(12);
  const eo = new Int8Array(12);
  const seenC = new Array(8).fill(false);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const first = s[CORNER_FACELET[i][ori]];
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      const cc = CORNER_COLOR[k];
      if (cc[0] === first && cc[1] === col1 && cc[2] === col2) { j = k; break; }
    }
    if (j < 0 || seenC[j]) return null;
    seenC[j] = true;
    cp[i] = j;
    co[i] = ori;
  }
  const seenE = new Array(12).fill(false);
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = -1;
    let o = 0;
    for (let k = 0; k < 12; k++) {
      const ec = EDGE_COLOR[k];
      if (ec[0] === a && ec[1] === b) { j = k; o = 0; break; }
      if (ec[0] === b && ec[1] === a) { j = k; o = 1; break; }
    }
    if (j < 0 || seenE[j]) return null;
    seenE[j] = true;
    ep[i] = j;
    eo[i] = o;
  }
  const c = { cp, co, ep, eo };
  if (toFacelets(cp, co, ep, eo) !== s) return null;
  return c;
}

// ---------------------------------------------------------------------------
// Search. Fixed node budget per cube; nothing here reads a clock.
// ---------------------------------------------------------------------------

// Work budget per cube (nodes across both phases). Tune from measurements:
// larger finds shorter solutions, smaller runs faster.
const NODES_PER_CUBE = 10000000;
// Nodes one phase-2 call may spend; a call that cannot finish in this many
// nodes is abandoned so the search moves on to other G1 states.
const P2_CALL_NODES = 500000;

const DEBUG = false;
let nodes = 0;
let nodeLimit = NODES_PER_CUBE;
let p2NodeCap = 1000000000;
let firstOnly = false;
let bestLen = 99;
let bestPath = null;
let d1cur = 0;
let g1Seen = 0;
let p2Calls = 0;

// Phase-1 state: only the three coordinates, kept incrementally. The cubie
// state is NOT maintained during the search; at a G1 node it is rebuilt by
// replaying the path from the start cube (cheap, and G1 nodes are rare).
let tw = 0;
let fl = 0;
let sl = 0;
const startCp = new Int8Array(8);
const startEp = new Int8Array(12);
const rpCp = new Int8Array(8);
const rpEp = new Int8Array(12);
const rpTcp = new Int8Array(8);
const rpTep = new Int8Array(12);
const path1 = new Array(24).fill(0);
const path2 = new Array(24).fill(0);

// Rebuild the cubie (cp, ep) of the cube reached by path1[0..depth) from the
// start cube. Only cp/ep are needed: at a G1 node twist and flip are 0, and
// phase 2 needs the corner / edge / slice permutations.
function replay(depth) {
  rpCp.set(startCp);
  rpEp.set(startEp);
  for (let d = 0; d < depth; d++) {
    const m = path1[d];
    const b = m * 8;
    for (let i = 0; i < 8; i++) rpTcp[i] = rpCp[MV_CP[b + i]];
    for (let i = 0; i < 8; i++) rpCp[i] = rpTcp[i];
    const b2 = m * 12;
    for (let i = 0; i < 12; i++) rpTep[i] = rpEp[MV_EP[b2 + i]];
    for (let i = 0; i < 12; i++) rpEp[i] = rpTep[i];
  }
}

function h2of(c, e, s, a, b) {
  const x = csPrun[c * 24 + s];
  const y = esPrun[e * 24 + s];
  const z = udPrun[a * 1680 + b];
  let h = x > y ? x : y;
  return z > h ? z : h;
}

function dfs2(depth, limit, prevFace, c, e, s, a, b) {
  if (++nodes > nodeLimit || nodes > p2NodeCap) return false;
  const h = h2of(c, e, s, a, b);
  if (depth + h > limit) return false;
  if (h === 0) {
    bestLen = d1cur + depth;
    bestPath = path1.slice(0, d1cur).concat(path2.slice(0, depth));
    return true;
  }
  if (depth >= limit) return false;
  for (let k = 0; k < 10; k++) {
    const m = G1[k];
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (((f + 3) % 6) === prevFace && f < prevFace) continue;
    path2[depth] = m;
    if (dfs2(depth + 1, limit, f, cM10[c * 10 + k], eM10[e * 10 + k], sM10[s * 10 + k], aM10[a * 10 + k], bM10[b * 10 + k])) return true;
    if (nodes > nodeLimit || nodes > p2NodeCap) return false;
  }
  return false;
}

function tryPhase2(c, e, s, a, b, maxLen) {
  p2Calls++;
  const h2 = h2of(c, e, s, a, b);
  if (h2 > maxLen) return false;
  p2NodeCap = nodes + P2_CALL_NODES;
  for (let lim = h2; lim <= maxLen; lim++) {
    if (dfs2(0, lim, -1, c, e, s, a, b)) return true;
    if (nodes > nodeLimit || nodes > p2NodeCap) return false;
  }
  return false;
}

// Per-depth scratch for the move-ordering candidate lists (depth <= 24).
const MAXD = 24;
const ordM = [];
const ordH = [];
const ordTw = [];
const ordFl = [];
const ordSl = [];
for (let d = 0; d < MAXD; d++) {
  ordM.push(new Int8Array(18));
  ordH.push(new Int8Array(18));
  ordTw.push(new Int16Array(18));
  ordFl.push(new Int16Array(18));
  ordSl.push(new Int16Array(18));
}

function dfs1(depth, limit, prevFace) {
  if (++nodes > nodeLimit) return;
  const ha = twFlPrun[tw * 2048 + fl];
  const hb = slicePrun[sl];
  const h = ha > hb ? ha : hb;
  if (depth + h > limit) return;
  if (h === 0) {
    g1Seen++;
    replay(depth);
    const c = permAt(rpCp, 0, 8);
    const e = permAt(rpEp, 0, 8);
    const s = slicePermAt(rpEp);
    const a = groupAt(rpCp, 0, 8, 4);
    const b = groupAt(rpEp, 0, 8, 4);
    const h2 = h2of(c, e, s, a, b);
    if (depth + h2 < bestLen) {
      d1cur = depth;
      if (h2 === 0) {
        bestLen = depth;
        bestPath = path1.slice(0, depth);
      } else {
        tryPhase2(c, e, s, a, b, bestLen - 1 - depth);
      }
    }
    if (firstOnly && bestPath !== null) return;
  }
  if (depth >= limit) return;
  if (depth >= bestLen) return;
  // Order the next moves by the child's heuristic (lowest first): the search
  // descends toward G1 instead of wandering the lexicographic order. Children
  // that cannot reach G1 within the limit are dropped here, so every recursive
  // call below is a counted node and the budget truly bounds the work.
  const mArr = ordM[depth];
  const hArr = ordH[depth];
  const twArr = ordTw[depth];
  const flArr = ordFl[depth];
  const slArr = ordSl[depth];
  let nc = 0;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (((f + 3) % 6) === prevFace && f < prevFace) continue;
    const tw2 = twM[tw * 18 + m];
    const fl2 = flM[fl * 18 + m];
    const sl2 = slM[sl * 18 + m];
    const ca = twFlPrun[tw2 * 2048 + fl2];
    const cb = slicePrun[sl2];
    const ch = ca > cb ? ca : cb;
    if (depth + 1 + ch > limit) continue;
    let j = nc;
    while (j > 0 && (hArr[j - 1] > ch || (hArr[j - 1] === ch && mArr[j - 1] > m))) {
      mArr[j] = mArr[j - 1];
      hArr[j] = hArr[j - 1];
      twArr[j] = twArr[j - 1];
      flArr[j] = flArr[j - 1];
      slArr[j] = slArr[j - 1];
      j--;
    }
    mArr[j] = m;
    hArr[j] = ch;
    twArr[j] = tw2;
    flArr[j] = fl2;
    slArr[j] = sl2;
    nc++;
  }
  for (let i = 0; i < nc; i++) {
    const m = mArr[i];
    const otw = tw;
    const ofl = fl;
    const osl = sl;
    tw = twArr[i];
    fl = flArr[i];
    sl = slArr[i];
    path1[depth] = m;
    dfs1(depth + 1, limit, (m / 3) | 0);
    tw = otw;
    fl = ofl;
    sl = osl;
    if (firstOnly && bestPath !== null) return;
    if (nodes > nodeLimit) return;
  }
}

function solveCube(facelets) {
  const c = fromFacelets(facelets);
  if (!c) return [];
  startCp.set(c.cp);
  startEp.set(c.ep);
  tw = twistIndex(c.co);
  fl = flipIndex(c.eo);
  sl = sliceIndex(c.ep);
  nodes = 0;
  nodeLimit = NODES_PER_CUBE;
  firstOnly = false;
  bestLen = 99;
  bestPath = null;
  g1Seen = 0;
  p2Calls = 0;
  dfs1(0, 12, -1);
  if (bestPath === null) {
    // Unbounded first-solution fallback; in practice never reached, since the
    // first G1 state of the search above already yields a solution.
    nodes = 0;
    nodeLimit = 1000000000;
    firstOnly = true;
    bestLen = 99;
    bestPath = null;
    dfs1(0, 12, -1);
    firstOnly = false;
  }
  if (DEBUG) console.error('cube nodes=' + nodes + ' best=' + bestLen + ' g1=' + g1Seen + ' p2=' + p2Calls);
  if (bestPath === null) return [];
  // Merge the phase boundary: if phase-1's last move and phase-2's first move
  // turn the same face, combine them into one move (or cancel them).
  if (d1cur > 0 && d1cur < bestPath.length) {
    const a = bestPath[d1cur - 1];
    const b = bestPath[d1cur];
    if ((a / 3 | 0) === (b / 3 | 0)) {
      const q = (a % 3 + 1) + (b % 3 + 1);
      if (q % 4 === 0) {
        bestPath.splice(d1cur - 1, 2);
      } else {
        bestPath[d1cur - 1] = (a / 3 | 0) * 3 + ((q % 4) - 1);
        bestPath.splice(d1cur, 1);
      }
    }
  }
  return bestPath;
}

// ---------------------------------------------------------------------------
// Run: read every instance, solve it, write its solution.
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const sol = solveCube(facelets);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
}
