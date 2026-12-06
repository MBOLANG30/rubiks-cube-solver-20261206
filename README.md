# Deterministic two-phase cube solver

A Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver,
6 December 2026" bounty. It solves ten scrambled 3x3x3 cubes in one run.

The solver is an original two-phase (Kociemba) implementation written from
scratch in plain JavaScript: a cubie model (corners + edges), pruning tables
generated deterministically at startup, and an IDA* search with a fixed node
budget per cube, so two runs produce byte-identical output. No randomness, no
clock, no network.

## Run

```
MAKEFUN_INPUT_DIR=<input-dir> MAKEFUN_OUTPUT_DIR=<output-dir> node main.ts
```

It reads `<input-dir>/<id>/cube.txt` (a 54-letter facelet string) for every
instance and writes `<output-dir>/<id>/solution.txt` (moves space-separated).
