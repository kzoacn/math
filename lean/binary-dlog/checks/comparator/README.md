# Comparator challenge: binary discrete logarithms are in polynomial time

[Comparator](https://github.com/leanprover/comparator) (`lake comparator`, Lake ≥ 4.35) judges a
*solution* module against a *challenge* module: the named theorem must have exactly the type written
in the challenge (every constant reachable from that type is compared as a term, so no definition
under the statement can differ), its proof may use only the permitted axioms, and the proof closure
is replayed by Lean's kernel and by the external kernels named in the configuration.

The challenge here states the result in the vocabulary of complexity theory as Mathlib and
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) use it, rather than as
a raw transition table:

```lean
theorem BinaryDLP.isPolyTime_binaryDiscreteLog : ComplexityTheory.IsPolyTime BinaryDLP.binaryDiscreteLog
```

`IsPolyTime f` is `Nonempty (Turing.TM2ComputableInPolyTime …)`: a `Turing.FinTM2` stack machine
computes `f` within a polynomial number of steps in the length of the canonical bitstring encoding of
the input (each bit `b` becomes the block `[true, b, false]`). `binaryDiscreteLog w` is the answer
`BinaryDLP.Correct w` demands: the order of `g` and the least discrete logarithm of `h` base `g`
modulo `f`, or the nonmembership certificate, and `[false, false]` for an invalid word.

## Files

In `formal/`, library `PolyTime` (added to `lakefile.toml`, not a default target):

- `PolyTime/Challenge.lean`: the challenge, importing only Mathlib. It copies the problem
  (`poly`, `Valid`, `number`, `Answer`, `Correct`) verbatim from `BinaryPT/PublicStatement.lean`,
  copies `BitstringEncoding` and `ComplexityTheory.IsPolyTime` verbatim from formal-conjectures
  (Apache-2.0), defines `binaryDiscreteLog`, and states the theorem with `sorry`. The single-tape
  machine model of `PublicStatement` does not appear in it.
- `PolyTime/Spec.lean`: the solution side's copy of the shared definitions. It imports
  `BinaryPT.PublicStatement` for the problem and repeats the challenge's formal-conjectures block
  and `binaryDiscreteLog` byte for byte (both files are generated from one source), so that the
  solution's constants elaborate to the challenge's terms; two small lemmas follow.
- `PolyTime/Bridge.lean`: `isPolyTime_binaryDiscreteLog_of_polynomialTime : PolynomialTime →
  IsPolyTime binaryDiscreteLog`. `Correct` is single-valued; a five-stack machine decodes the
  blocks, simulates the single-tape machine one stack step per tape step, and re-encodes the output
  within `4n + 3(n+2)^k + 10` steps for encoded length `n`. Mathlib's `TM1to0` and `TM2to1` carry
  no step counts and are not used.
- `PolyTime/Solution.lean`: the theorem, as the bridge applied to `BinaryDLP.polynomial_time`.

Here: `comparator.json` names the two modules, the theorem, no definition holes, the three standard
axioms, and the external kernels `leanchecker-paranoid` and `nanoda`.

Comparator compares every constant reachable from the theorem's type as a term, which reaches the
proofs inside the `BitstringEncoding` instances, so the challenge's and the solution's copies must
elaborate to identical terms although they live in differently shaped modules. Three things stood
in the way, all about names that carry the module's name.
- One formal-conjectures lemma is `private`, so the lemma that uses it would differ. Both copies
  drop that `private`.
- Lean shares match auxiliaries within a module: in the one-file challenge, `poly` and `delimit`
  would share one matcher, while on the solution side they live in different modules and have one
  each. The challenge therefore puts the formal-conjectures block first, so `delimit` gets its own
  matcher as in `Spec`, and disables code generation for `poly`'s matcher
  (`set_option bootstrap.genMatcherCode false in`), which gives it a separate cache key and leaves
  the term unchanged; `poly` is noncomputable anyway.
- The `grind` proof of `undelimitBlocksAux_flatten_delimit` used the equation lemmas of
  `undelimitBlocksAux`, whose overlapping patterns make their proofs go through private matcher
  lemmas. Both copies prove that lemma by unfolding and rewriting instead.

Every other constant reachable from the statement is identical in the two copies: the closure was
hashed in both environments (6,793 constants, 44 outside Mathlib) and, after the three changes,
none differs.

## Running it from exports

The project pins Lean 4.33.1, whose Lake has no `comparator` command, so the judge runs from exports:

1. In `formal/`: `lake build PolyTime.Challenge`, then `lake build PolyTime.Solution`.
2. Export both modules with the same `lean4export` (built against Lean 4.33.1), with Comparator's
   target list:
   `Quot Quot.mk Quot.lift Quot.ind BinaryDLP.isPolyTime_binaryDiscreteLog propext Quot.sound
   Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land
   Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
   String.mk Char optParam autoParam semiOutParam outParam`.
3. With a Lean 4.36.0 toolchain's `bin` on `PATH` (it ships `leanchecker-paranoid` and `nanoda_bin`;
   `bwrap` is also needed):

   ```bash
   lake comparator --config comparator.json \
     --challenge-from-export challenge.ndjson --solution-from-export solution.ndjson
   ```

## Result (16 Dec 2026, commit 50ed677)

Run on a 48-core machine with the project's pinned toolchain (Lean 4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`), the solution built inside bubblewrap without network:

| step | result |
|---|---|
| `lake build PolyTime.Challenge`, `lake build PolyTime.Bridge` | exit 0, no warnings except the challenge's `sorry` |
| `lake build PolyTime.Solution` (736 project modules) | exit 0 in 175 s, 0 warnings |
| exports | challenge 27.2 MB, solution 698 MB (sha256 `cf53a6f0…`, `73e0a3a6…`) |
| `lake comparator` (Lean 4.36.0) | Lean paranoid, nanoda and Lean default kernels accept; "Your solution is okay!", exit 0 in 308 s |
| control: challenge export judged as the solution | exit 1, `Illegal axiom detected: 'sorryAx'` |
| `con-ron --verified`, `con-leche --verified` on the solution export | both accept 77,146 declarations |

Axioms of `BinaryDLP.isPolyTime_binaryDiscreteLog`: `propext`, `Classical.choice`, `Quot.sound`.

What this certifies: Lean's kernel and the external kernels agree that, in Lean plus Mathlib, the
function `binaryDiscreteLog` on bitstrings is computed by some fixed stack machine within a
polynomial step bound; the polynomial's exponent is the `k` of `polynomial_time`, which the proof
does not bound. The specification's faithfulness to the informal claim is a separate question.
