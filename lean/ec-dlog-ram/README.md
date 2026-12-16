# Elliptic curve discrete logarithms in a charged arithmetic RAM model

[Main theorem](certified/ECSolve/PaperSphereEndToEnd.lean) · [All finite fields](certified/ECSolve/PaperSphereFields.lean) · [Cost model and proof guide](certified/PAPER.md)

The solver returns the least nonnegative logarithm or a failure word. An optional second output gives the order of the base point. The input includes the explicit finite field, curve and two points. It requires no group order.

The theorem `ECSolve.FineDigits.Sphere.Binary.end_to_end` gives a uniform clock of rate $L_q[1/2,\sqrt{12}]$ for the charges in `Binary.timed`. It combines binary StackVM stages with a numerical search priced by explicit formulas for arithmetic kernels, table construction and traversal. The proof bounds these charges. Deriving the prices from primitive RAM instructions or single-tape transitions remains open.

This is a separate Lean 4.37.0 port of the [archived solver](../ec-dlog-lean/). It leaves the archived toolchain and the [single-tape checks](../ec-dlog-sqrt12/) unchanged. The [specification](certified/ECSolve/Specification.lean) differs from the archive only in the import path for the real square root.

## Verification

From this directory with Elan installed, run

```sh
cd certified
lake exe cache get
lake build
./check-paper.sh
lake env lean --run ReplayPaper.lean
```

The script checks all local modules against the standard axiom allowlist and runs Lean's kernel checker on both final modules. The last command replays the project declarations reachable from the theorems over an environment containing only external dependencies. The port retains legacy compiler warnings.
