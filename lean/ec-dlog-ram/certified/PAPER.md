# The December 15 bound in Lean 4.37

The main theorem is [`ECSolve.FineDigits.Sphere.Binary.end_to_end`](ECSolve/PaperSphereEndToEnd.lean).
For every promised curve input, the same fixed programs return the least
nonnegative logarithm or the failure word. The second mode also returns
the least positive period, including when the logarithm does not exist.
One clock bounds both modes and satisfies `Specification.rate t (√12)`.
There is no theorem hypothesis about a solver, a trace, a group order,
an approximation oracle or an input-size threshold.
[`Binary.all_fields`](ECSolve/PaperSphereFields.lean) transfers the result
to every finite field with any supplied presentation isomorphism.

The result uses a **charged arithmetic RAM model**. The binary stages
are timed in StackVM transitions. The numeric kernels have explicit
charges for integer, rational and field operations, tables, and loops.
The constant √12 applies to that model. The single-tape bit complexity
theorem in [Verification.lean](ECSolve/Verification.lean) retains its
existential constant.

The proof follows [Zhang, December 15, §§5–9](https://raw.githubusercontent.com/kzoacn/math/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/paper.pdf).

## Reproduction

From `lean/ec-dlog-ram/certified`, use the pinned Lean and
Mathlib 4.37.0 toolchain. With the dependencies in place, run

```sh
lake build
./check-paper.sh
```

The default build imports the theorem and prints its axioms. The script
builds every project module, checks project declarations against the
axiom allowlist and replays the two final modules with Lean's kernel.
Run `lake env lean --run ReplayPaper.lean` to replay the local proof
closure over external dependencies alone. To include the external
dependencies in a fresh kernel replay, run
`lake env leanchecker --fresh ECSolve.PaperSphereEndToEnd`.

## What is timed

[PaperSphereEndToEnd](ECSolve/PaperSphereEndToEnd.lean) defines
`Binary.evaluate`, `Binary.solve` and `Binary.timed`. The first returns
a value and a cost. The executable projection erases the auxiliary sample
ledger. `Binary.erasure` proves the observed value agrees with that projection.
The timesteps of the observer itself are excluded.

1. [PaperSphereMachine](ECSolve/PaperSphereMachine.lean) supplies a fixed
   binary preprocessor for projection, the short-order test, the guard,
   and both prepared payloads. The field and its operations come from the
   typed input. [PaperSphereGuard](ECSolve/PaperSphereGuard.lean) proves
   the guard admits one finite program by eventual capacity and a finite
   table of exceptional characteristic and field-size pairs. The proof
   is existential and does not extract a numerical threshold.
2. [PaperSphereBinary](ECSolve/PaperSphereBinary.lean) runs on
   `Specification.input D`. [PaperSphereDecode](ECSolve/PaperSphereDecode.lean)
   parses the header. The small branch uses a fixed scanner. The other
   branch follows the adaptive request program with cached columns.
3. [PaperSphereSampleRate](ECSolve/PaperSphereSampleRate.lean) combines
   grid, window and Gaussian work at each CRT node. The number of nodes,
   calls, and branches comes from the finite index sets of the evaluator.
   [PaperSphereExecuteRate](ECSolve/PaperSphereExecuteRate.lean) adds
   preparation, shared levels, coefficient tables, reductions, CRT,
   interpolation, readout and the final matrix calculation.
4. [PaperSphereWire](ECSolve/PaperSphereWire.lean) supplies both output
   programs. [PaperSphereMachineCoverage](ECSolve/PaperSphereMachineCoverage.lean)
   bounds bit transfers. `Binary.runtime` combines these charges with the
   decoder, seed scan, controller and all logged requests.

The model prices high-level kernels by formulas. For example,
[PaperLLLCost](ECSolve/PaperLLLCost.lean) charges the LLL fuel and
measured closest-vector visits, with polynomial allowances for basis
updates and scalar operations. [PaperSphereCallsTariff](ECSolve/PaperSphereCallsTariff.lean)
prices window work per frequency. These prices define the model.
There is no instruction-level simulation of all numerical kernels,
bit-cost bound for arbitrary-precision RAM arithmetic, or claim about
the runtime of the Lean compiler's generated code. In particular, the
proof does not derive those kernel prices from a primitive RAM instruction
set. The distinction matters when comparing this bound to machine timings.

## Mathematical correctness


[PaperSphereExecute](ECSolve/PaperSphereExecute.lean) defines the executable
`Sphere.execute`. Lean proves `Sphere.execute_correct` for every input.
The answer uses finite CRT, interpolation and coefficient tables. It discards
the accounting log. Its correctness theorem makes no time claim.

[PaperSphereAlgorithm](ECSolve/PaperSphereAlgorithm.lean) defines
`ECSolve.FineDigits.Sphere.solve`. Its theorem `Sphere.correct` proves
`Specification.correctPair D (solve D).1 (solve D).2` for every
`Primary.CurveInput`. There is no assumption on the answers to queries.
The proof uses the following chain.

- [PaperSphereIsolation](ECSolve/PaperSphereIsolation.lean) proves the
  balanced expansion minimizes squared norm uniquely. The adaptive search
  keeps the doubling and bisection driver. [PaperSphereDriver](ECSolve/PaperSphereDriver.lean)
  proves that every interval visited has at most one nonzero weight.
  [PaperSpherePrefix](ECSolve/PaperSpherePrefix.lean) detects this weight
  by testing radii up to a⌊B/2⌋². The initial base query is empty.
- [PaperSphereChart](ECSolve/PaperSphereChart.lean) translates the signed
  digits to a larger alphabet and proves the curve-weight identity for
  every radius. [PaperSphereParameters](ECSolve/PaperSphereParameters.lean)
  gives the truncation and interpolation bounds and proves eventual field
  capacity. [PaperSphereComplete](ECSolve/PaperSphereComplete.lean)
  handles the finite-scan fallback.
- [PaperSphereGrid](ECSolve/PaperSphereGrid.lean) computes the weighted
  lattice sums with parity substitution and one extra affine interval
  for the scalar index. [PaperWindowExecutable](ECSolve/PaperWindowExecutable.lean)
  evaluates the interval restrictions with rational Gaussian approximations.
- [PaperSphereOuter](ECSolve/PaperSphereOuter.lean) reconstructs the signed
  rows through auxiliary primes and lifted interpolation.
  [PaperSphereLiftCorrect](ECSolve/PaperSphereLiftCorrect.lean) supplies
  their bases from the chart. [PaperSphereFinish](ECSolve/PaperSphereFinish.lean)
  proves recovery by the cubic solver.

The mathematical definition `Sphere.solve` uses noncomputable algebraic
operations. The finite implementation uses `Sphere.packedEval` with
materialized coefficient and level tables. The older `Sphere.erase`
theorem concerns only the mathematical answer.

## Checked results

- [PaperRate](ECSolve/PaperRate.lean) gives the rounded grouped radix, shows
  that max(6/t + t/2, 12/t) has minimum √12 at t = √12, and converts the
  integer cost envelope to the field-size rate.
- [PaperSearch](ECSolve/PaperSearch.lean) applies that radix to the existing
  solver. It proves answer correctness, the rate for the candidate pool,
  and a bound on the sum of calls with unequal costs.
- [PaperRadix](ECSolve/PaperRadix.lean) implements the §5.1 radix in
  `Admissible.solve`. The first admissible A is at most two above the
  starting power of two. The proofs cover oddness, capacity, exclusion of
  p from the level, and correctness on every curve input. The new grouped
  radix is at most 2^(5 ceil(√n)) times the old one. Raising this factor
  to the twelfth power changes the clock parameter from k to k+15.
  `Admissible.search_work` uses the new radix in the trace hypotheses.
- [PaperCounts](ECSolve/PaperCounts.lean) counts low-level frequency tuples
  and dyadic groups under the size hypotheses in §§6–7.
- [PaperDense](ECSolve/PaperDense.lean) proves that on a full list of
  distinct nodes the existing Lagrange counter charges at least the cube
  of the list length. At the grouped dimension this eventually exceeds
  any clock of rate √12. This only concerns the existing dense routine.
- [PaperGeometric](ECSolve/PaperGeometric.lean) and [PaperWeights](ECSolve/PaperWeights.lean)
  derive the §8.1 recurrences and prove coefficient recovery.
  [PaperNodes](ECSolve/PaperNodes.lean) finds suitable nodes from N²+2
  candidates. [PaperReadout](ECSolve/PaperReadout.lean) charges at most
  60N+15 operations plus all sample costs per requested coefficient,
  counting a field power as one operation. Node selection is separate.

- [PaperShell](ECSolve/PaperShell.lean) derives common weights from the
  relation criterion of Lemma 5.1 and transfers them to finite shell lists.
- [PaperRecursion](ECSolve/PaperRecursion.lean) proves exact evaluation of
  half-open boxes for a finite plan of arbitrary depth. Each step supplies
  normalized shell data and scale inequalities. The proof propagates the
  radius through every signed branch down to terminal enumeration.
- [PaperLift](ECSolve/PaperLift.lean) enumerates the integer pairs in
  each two-square shell, proves the exact membership condition after lifting
  and derives normalized layers from the truncated relation criterion.
  [PaperSchedule](ECSolve/PaperSchedule.lean) rounds the fifth root up to a
  power of two. Two steps halve the excess exponent above 32.
  [PaperTerminal](ECSolve/PaperTerminal.lean) bounds the number of terminal
  vectors by (4W)^m at width W using a geometric series.
  For an input width 2^e, `ShortBox.scheduled_box` proves the box identity
  with at most 2^(m(36+4 ceil(log₂(e+1)))) formal signed paths, assuming
  `ShellLaw`. This counts the outer branches only. Shell variables are
  summed inside a branch. Enumerating the finite sets directly would be
  too expensive for the desired algorithm.
- [PaperVoronoi](ECSolve/PaperVoronoi.lean) proves the parity representative
  test, preservation of the doubled cell and the 3^m step bound per scale.
  [PaperCVP](ECSolve/PaperCVP.lean) handles arbitrary integral target scores
  by doubling the metric. `Voronoi.Metric.solve` proves the query minimizes
  the integral quadratic cost given a covering list. `small_cover` proves
  existence of such a list of size at most 2^(m+1) by well-ordering.
- [PaperPrefix](ECSolve/PaperPrefix.lean) and [PaperCover](ECSolve/PaperCover.lean)
  construct covering lists recursively. Each prefix reuses the previous
  list for all parities and all offsets. [PaperRounding](ECSolve/PaperRounding.lean)
  proves the parity rounding estimate and `nearest_reduced` for metrics
  with a triangular decomposition satisfying the successive squared length
  bound on each prefix. We allow offsets up to 2^n at rank n. This gives
  a simpler enumeration than the paper's square-root cutoff and retains
  single exponential growth. The enumeration count `calls` is at most
  4·4^m. It excludes the work inside a query and basis reduction.
  [PaperCVPExample](ECSolve/PaperCVPExample.lean) proves optimality for a
  sheared two-dimensional lattice and checks the computed answer (5,−7).
- [PaperFrequency](ECSolve/PaperFrequency.lean) and
  [PaperPrecision](ECSolve/PaperPrecision.lean) control the damped Fourier
  expansion and its aliases. [PaperGuard](ECSolve/PaperGuard.lean) adds
  joint dyadic windows. [PaperSamples](ECSolve/PaperSamples.lean) proves
  error at most 2^(-p-4) with exact complex accumulation under the stated
  mass, width, weight and endpoint sample accuracy hypotheses.
  [PaperHalfGrid](ECSolve/PaperHalfGrid.lean) checks the signed index identities.

The ports of [HalfGrid](../formal/ECIdentity/HalfGrid.lean) and
[ShortWindow](../formal/ECIdentity/ShortWindow.lean) come from
[Zhang's MIT-licensed supplement](https://github.com/kzoacn/math/tree/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/ec-dlog/research).

## Theta series and common weights

[PaperThetaLaw](ECSolve/PaperThetaLaw.lean) proves the rational weight
identity in Lemma 5.1 for the two-square norm with B = A²+1. For every
positive dimension m, `common_weights` gives a single rational vector
through floor(m(4B)²/12) that evaluates to one on every residue label.
`shell_law` transports this result to characteristic-zero fields.
`complex_box` applies it to the scheduled recursion, removing the shell
hypothesis from both the indicator identity and the signed path bound.
`prime_weights` retains the same cutoff away from a common denominator.

- [PaperTheta](ECSolve/PaperTheta.lean) proves that every rational linear
  relation on the full coefficient sequences has coefficient sum zero.
  Translating a ball between residue classes increases its radius by a
  bounded amount. Polynomial growth forces arbitrarily small relative
  increases at some radii. Comparing all the classes there proves the claim.
- [PaperThetaFinite](ECSolve/PaperThetaFinite.lean) uses stabilization of
  descending subspaces to prove `finite_weights` unconditionally for each
  A and dimension. This gives no bound on the cutoff H.
  [PaperThetaReduction](ECSolve/PaperThetaReduction.lean) clears denominators
  and proves the result modulo every prime outside a finite exceptional set
  for each fixed A and dimension.
- [PaperSturm](ECSolve/PaperSturm.lean) proves the characteristic-zero
  Sturm bound for arithmetic subgroups with strict period one by taking
  the modular-form norm. [PaperGamma](ECSolve/PaperGamma.lean) proves the
  index of Γ₁(N) is at most N² by encoding each coset by its first column.
  [PaperThetaBound](ECSolve/PaperThetaBound.lean) recovers the exact cutoff
  floor(m(4B)²/12) from modularity of the coefficient sequences.
- [PaperThetaProduct](ECSolve/PaperThetaProduct.lean) proves the convolution
  identity reducing modularity to a single pair of integer variables.
  [PaperThetaSeries](ECSolve/PaperThetaSeries.lean) proves convergence,
  holomorphy and boundedness at infinity. [PaperThetaLattice](ECSolve/PaperThetaLattice.lean)
  identifies this series with the rotated lattice Gaussian sum.
- [PaperJacobi](ECSolve/PaperJacobi.lean) normalizes two Jacobi factors.
  [PaperThetaGroup](ECSolve/PaperThetaGroup.lean) proves their transformation
  law by Euclidean descent using even quotients. [PaperThetaPair](ECSolve/PaperThetaPair.lean)
  matches the factors to the lattice and handles integral shifts.
  [PaperThetaLaw](ECSolve/PaperThetaLaw.lean) proves that the phase cancels
  for Γ₁(4B).
- [PaperThetaGrowth](ECSolve/PaperThetaGrowth.lean) bounds the series by
  9(1+1/Im τ). [PaperThetaCusps](ECSolve/PaperThetaCusps.lean) uses this
  bound on a vertical strip and periodicity to prove boundedness at every
  cusp from the transformation law.

## Constructive steps toward the cost bound

- [PaperCompressed](ECSolve/PaperCompressed.lean) computes simultaneous
  rational weights by convolution and elimination. Each round generates at
  most (A²+1)(H+1) equations and retains at most H+1. The compiler uses a
  proved equivalent enumeration with coordinates bounded by ⌊√H⌋.
  [PaperConstruct](ECSolve/PaperConstruct.lean) clears denominators and
  supplies executable levels for the decoder. The regression for Example 5.2
  finds c₀ = c₂ = 1 with all other entries zero.
- [PaperFiniteDecode](ECSolve/PaperFiniteDecode.lean) proves a variant for
  every prime characteristic. Use one integer polynomial lift for each
  represented output across all its representations. Recover coefficients
  modulo p times the product of level denominators, then divide in the
  integers before field evaluation. This works even when p divides that
  product. It does not prove the direct modular theta identity.
- [PaperGaussianLeaf](ECSolve/PaperGaussianLeaf.lean) bounds translated
  leaf errors under metric reduction and separation assumptions.
  [PaperGaussian](ECSolve/PaperGaussian.lean) propagates initial and
  rounding errors through normalized Gaussian duplication.
- [PaperEndpoint](ECSolve/PaperEndpoint.lean) and
  [PaperBranchEvaluate](ECSolve/PaperBranchEvaluate.lean) propagate branch
  accuracy through endpoint sampling and extrapolation.
  [PaperBranchCost](ECSolve/PaperBranchCost.lean) bounds scheduled queries
  given dimension, grouping and per-branch work bounds.
- [PaperIntegrationShift](ECSolve/PaperIntegrationShift.lean) proves
  cached prefix recovery from geometric rows with a sufficiently large
  distinct pool, valid scalars, initialized slots and family recovery.
  [PaperLiftedSearch](ECSolve/PaperLiftedSearch.lean) supplies the radix,
  proves solver correctness and derives the rate for a trace satisfying
  its budget. The trace is still a separate argument.

## Weight size, numerical evaluation and counted reconstruction

- [PaperWeightBounds](ECSolve/PaperWeightBounds.lean) selects independent
  coefficient rows, solves the Gram system by Cramer's rule and transfers
  the solution to their span. `bounded_level` bounds the denominator and
  absolute weights by 2^bits with bits polynomial in cutoff and dimension.
  This existence proof does not bound the pivots in `Compressed.system`.
- [PaperSignedSamples](ECSolve/PaperSignedSamples.lean) proves recovery
  from auxiliary scalar samples. The construction shifts signed exponents,
  interpolates along the auxiliary fields, reconstructs integer coefficients
  by CRT and divides out the shell factor before undoing the shift.
  The hypotheses include enough distinct primes above the degree bound.
- [PaperGaussianEval](ECSolve/PaperGaussianEval.lean) computes rational rows
  with dyadic square roots and component rounding. `Eval.valid` verifies
  local arithmetic given the initial data, weights, identities and bounds.
- [PaperIntegrationCostBoxes](ECSolve/PaperIntegrationCostBoxes.lean)
  proves correctness and a construction cost for the prefix table. It
  charges one generator scan, shifts and initialization for each sign,
  N sample evaluations per sign and cached coefficient reads. The counter
  treats field powers as single operations and assumes callback costs.

## Executable inputs and preparation

- [PaperSelect](ECSolve/PaperSelect.lean) preserves original product rows
  alongside residuals. The decoder uses this selection algorithm.
  `Selection.integral` bounds the integer inputs of every elimination pass.
- [PaperSignedPrimeNode](ECSolve/PaperSignedPrimeNode.lean) constructs
  scalar samples on rectangles using the existing Gaussian solver.
  `presented_rectangle` combines trial-division prime selection, interpolation
  and signed recovery for nonzero bases and bounded quadratic exponents.
- [PaperGaussianStart](ECSolve/PaperGaussianStart.lean) sums rational
  parity terms and clamps the mass to at least one. For purely imaginary
  periods, `imaginary_start` proves the required initial accuracy from
  p+1+r bits per term and one guard bit for truncation.
- [PaperIntegrationMoreSetup](ECSolve/PaperIntegrationMoreSetup.lean)
  counts the shared field pool, sign list and cached rows. Early stopping
  bounds the generator scan by N²+2 candidates and each shift scan by
  N(K+1) times the number of edge slots plus two. The RAM model charges
  integer and field operations at unit cost.

## Arithmetic and downstream costs

- [PaperSelectedBounds](ECSolve/PaperSelectedBounds.lean) proves uniqueness
  on the computed support. Applying the Gram bound to that support gives
  polynomial bit bounds on the actual rational solution, every recursive
  back-substitution answer and the denominator-cleared level.
  [PaperSelectedCRT](ECSolve/PaperSelectedCRT.lean) sums the denominator
  allowances across plans built from these levels.
- [PaperGaussianPhase](ECSolve/PaperGaussianPhase.lean) supplies the exact
  mass and phase identities for purely imaginary periods with linear
  frequencies. For quadratic phases, `gram_recover` bounds recovery from
  approximate diagonal entries, one Gram column and one child.
- [PaperDimensionCache](ECSolve/PaperDimensionCache.lean) shares Fourier
  coefficients across samples. [PaperDimensionWork](ECSolve/PaperDimensionWork.lean)
  bounds the phase-call charge across a prime scan and a scheduled branch
  plan, conditional on the reduced phase costs and parameter bounds.
- [PaperDownstream](ECSolve/PaperDownstream.lean) extends the prepared
  table through matrix construction, elimination and readout.
  `Integration.finished_spec` proves the resulting field value agrees with
  the destination prefix. The RAM model assigns a cubic cost per cached
  elimination row. [PaperDownstreamBounds](ECSolve/PaperDownstreamBounds.lean)
  supplies the entry and readout costs in `Integration.finished_bound`.

## Mixed radices and the execution proof

- [PaperRequestLog](ECSolve/PaperRequestLog.lean) instruments adaptive
  requests. It proves eventual seed capacity and a uniform bound for the
  fallback scans. [PaperFineFinish](ECSolve/PaperFineFinish.lean) proves
  `FineDigits.run_builder` for a supplied accurate row builder.
- [PaperFineRate](ECSolve/PaperFineRate.lean) gives reconstruction order
  of rate 2/√12 using small query digits and grouped endpoint digits.
  [PaperFineTheta](ECSolve/PaperFineTheta.lean) expands the actual prefix.
  [PaperQuotientSplitProduct](ECSolve/PaperQuotientSplitProduct.lean)
  proves the signed expansion with a single affine test per quotient.
- [PaperQuotientSplitFlat](ECSolve/PaperQuotientSplitFlat.lean) flattens
  the weighted shell enumeration, with affine reconstruction and bounded
  coordinates. [PaperShellExponent](ECSolve/PaperShellExponent.lean)
  bounds the unshifted parameter exponent for the original quotient modes.
- [PaperNewtonPack](ECSolve/PaperNewtonPack.lean) proves that affine
  reconstruction preserves quadratic exponents. [PaperNewtonNode](ECSolve/PaperNewtonNode.lean)
  moves the large coefficients into unit powers and proves evaluation
  after signed separation. The strict exponent shift handles vanishing
  truncated bases without assuming their inverses evaluate to inverses.
- [PaperUniformizerOrder](ECSolve/PaperUniformizerOrder.lean) bounds
  the order of the deformation parameter by five using the discriminant.
  [PaperUniformizerPreparation](ECSolve/PaperUniformizerPreparation.lean)
  bounds the counted preparation of the parameter and slot rows by H Y^12.
  [PaperUniformizerNewtonRate](ECSolve/PaperUniformizerNewtonRate.lean)
  bounds the counted power tables and per-node evaluation for supplied
  Newton coefficients with bounded bit lengths.
- [PaperTeichCRT](ECSolve/PaperTeichCRT.lean) proves recovery from
  samples of products on the weighted grid. Different representations
  of the same output may yield different integer polynomials. The
  multiplicative lift makes them agree in a quotient at sufficient
  p-adic precision. The decoder divides out the p-part of the denominator
  before reduction and removes the remaining unit in the field.
- [PaperArithmetic](ECSolve/PaperArithmetic.lean) bounds temporary
  rational sizes in weight elimination. [PaperGramBuildSearch](ECSolve/PaperGramBuildSearch.lean)
  proves absolute error at most 2^(-m) for the rational Gaussian
  evaluator. The reference nearest-point search enumerates a finite box.

## Quantitative estimates

Write n = bitSpan q, H = 2^(k ceil(√n)), Y = Sphere.Y n and
W = (d+1)^(d+1) ceil(log₂ n)^(rd). The constants k and r are fixed
independently of the input and may increase when estimates are combined.

| Work | Bound | Lean module |
| --- | --- | --- |
| Input reduction cache | H Y² | [LiftCharges](ECSolve/PaperSphereLiftCharges.lean) |
| CRT, interpolation, readout and sums | H Y⁴ | [OutputRate](ECSolve/PaperSphereOutputRate.lean) |
| Outer grid arithmetic | H Y⁶ | [Arithmetic](ECSolve/PaperSphereArithmetic.lean) |
| Cubic recovery beyond setup | H Y⁶ | [FinishRate](ECSolve/PaperSphereFinishRate.lean) |
| Window enumeration and arithmetic | H Y⁶ W | [CallsWorkNode](ECSolve/PaperSphereCallsWorkNode.lean) |
| Gaussian solver charges | H Y⁶ W | [CallsNode](ECSolve/PaperSphereCallsNode.lean) |
| Chart preparation | H Y¹² | [LiftPrepare](ECSolve/PaperSphereLiftPrepare.lean) |

The number of requests and radii contributes another factor of the
form H. [PaperRate](ECSolve/PaperRate.lean) proves that the resulting
clock H (Y⁶ W + Y¹²) has the stated field-size rate. The weaker
`Sphere.call_rate` counts only invocations for the Gaussian part.
The final theorem uses `Sphere.sample_budget` with the full charges.
