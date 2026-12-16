import ECSolve.PaperSphereFields
import ECSolve.PaperSphereStages
import ECSolve.PaperSphereCallRate
import ECSolve.PaperSphereExecute
import ECSolve.PaperSphereLiftRecoverRate
import ECSolve.PaperSphereReadout
import ECSolve.PaperSphereCallsTotal
import ECSolve.PaperSphereCRT
import ECSolve.PaperSphereLiftRate
import ECSolve.PaperSphereAlgorithm
import ECSolve.PaperSphereRate
import ECSolve.PaperSphereReader
import ECSolve.PaperQuotientSplitSolveSet
import ECSolve.PaperUniformizerLiftParams
import ECSolve.PaperSphereSearch
import ECSolve.PaperSphereDriver
import ECSolve.PaperWindowExecutableCount
import ECSolve.PaperQuotientSplitNewtonDomain
import ECSolve.PaperUniformizerLiftSum
import ECSolve.PaperGridWindow
import ECSolve.PaperQuotientSplitNewtonSigned
import ECSolve.PaperQuotientSplitNewtonRoom
import ECSolve.PaperQuotientSplitTeichInterp
import ECSolve.PaperWindowScheduled
import ECSolve.PaperQuotientSplitNewtonCRT
import ECSolve.PaperUniformizerLiftNode
import ECSolve.PaperWindowCall
import ECSolve.PaperQuotientSplitOuterDegree
import ECSolve.PaperWindowModes
import ECSolve.PaperLLLAssembleRate
import ECSolve.PaperQuotientSplitNewtonTable
import ECSolve.PaperWindowApprox
import ECSolve.PaperUniformizerCoeffTables
import ECSolve.PaperLLLSquareGuard
import ECSolve.PaperWindowMass
import ECSolve.PaperLLLSquarePositive
import ECSolve.PaperLLLSquareRun
import ECSolve.PaperQuotientSplitDirect
import ECSolve.PaperUniformizerCoeffBuild
import ECSolve.PaperWindowRational
import ECSolve.PaperFieldBranch
import ECSolve.PaperLLLSourceRate
import ECSolve.PaperQuotientSplitOrdered
import ECSolve.PaperUniformizerCoeffRate
import ECSolve.PaperGridRound
import ECSolve.PaperFieldWeights
import ECSolve.PaperCVPFast
import ECSolve.PaperQuotientSplitCancel
import ECSolve.PaperUniformizerCoeffBatch
import ECSolve.PaperTeichCRT
import ECSolve.PaperUniformizerNewtonRate
import ECSolve.PaperGramBuildSearch
import ECSolve.PaperQuotientSplitProduct
import ECSolve.PaperGramRunLeaf
import ECSolve.PaperShellExponent
import ECSolve.PaperUniformizerRate
import ECSolve.PaperFineFinish
import ECSolve.PaperFineRate
import ECSolve.PaperDigitTop
import ECSolve.PaperFineTheta
import ECSolve.PaperNoShiftRate
import ECSolve.PaperGramLinearRecover
import ECSolve.PaperGramRun
import ECSolve.PaperNewtonJoint
import ECSolve.PaperQuotientSplit
import ECSolve.PaperUniformizerOrder
import ECSolve.PaperNodeChoiceRate
import ECSolve.PaperArithmetic
import ECSolve.PaperGramPoissonMatrix
import ECSolve.PaperFineProjection
import ECSolve.PaperFineReader
import ECSolve.PaperSelectedCRT
import ECSolve.PaperGaussianPhase
import ECSolve.PaperDownstreamBounds
import ECSolve.PaperDimensionWork
import ECSolve.PaperIntegrationMoreSetup
import ECSolve.PaperSignedPrimeNode
import ECSolve.PaperGaussianStart
import ECSolve.PaperWeightBounds
import ECSolve.PaperSignedSamples
import ECSolve.PaperGaussianEval
import ECSolve.PaperIntegrationCostBoxes
import ECSolve.PaperLiftedSearch
import ECSolve.PaperGaussianLeaf
import ECSolve.PaperFiniteDecode
import ECSolve.PaperIntegrationShift
import ECSolve.PaperBranchCost
import ECSolve.PaperThetaLaw
import ECSolve.PaperThetaCusps
import ECSolve.PaperThetaReduction
import ECSolve.PaperThetaLattice
import ECSolve.PaperCVPExample
import ECSolve.PaperCVP
import ECSolve.PaperTerminal
import ECSolve.PaperRadix
import ECSolve.PaperShell
import ECSolve.PaperRecursion
import ECSolve.PaperSamples
import ECSolve.PaperHalfGrid
import ECSolve.PaperDense
import ECSolve.PaperReadout

/-!
# December 15 cost analysis

The unconditional result is FineDigits.Sphere.Binary.end_to_end in
PaperSphereEndToEnd. It uses the charged arithmetic RAM model and fixed
binary programs for the preprocessing, fallback and output. The generic
trace bounds below are independent intermediate results.
-/

namespace ECSolve.PaperRate
open Filter Real ECIdentity.Rate SizeRate TraceCRT.BinaryPT Primary

/-- Independent of machine model. The input trace must account for
every operation of the implementation whose cost is being bounded. -/
theorem search_work {k r : ℕ} (trace : CurveInput → Trace)
    (h : ∀ D, chargesAt k r (bitSpan D.q) (trace D)) :
    ∃ time : ℕ → ℕ, Specification.rate time (√12) ∧
      ∀ D, Specification.correctPair D (solve D).1 (solve D).2 ∧
        (trace D).work ≤ time D.q :=
  ⟨clock k r, rate k r, fun D => ⟨correct D, work_le (h D)⟩⟩

/-- Uniformly in all explicit presentations, each sufficiently large
field supports geometric readout on any axis within the §8.1 size bound. -/
theorem geometric_readout (k : ℕ) :
    ∀ᶠ q in atTop, ∀ (B : Presentation), B.q = q →
      ∀ N ≤ axis k (bitSpan q), ∃ ξ, Geometric.choose B N = some ξ ∧
        ∀ (m : ℕ), m < N → ∀ (p : Polynomial B.K), p.degree < N →
          ∀ f : ℕ → TraceRead.Run B.K,
            (∀ i < N, (f i).val = p.eval (Geometric.node ξ i)) →
            (Geometric.read ξ N m f).val = p.coeff m ∧
            (Geometric.read ξ N m f).cost ≤ 60*N + 15 + ∑ i ∈ Finset.range N, (f i).cost := by
  filter_upwards [axis_room k] with q hq
  intro B hb N hn
  have hr : N^2+2 ≤ B.q := by
    rw [hb]
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left hn 2) 2).trans hq
  obtain ⟨ξ,he,hξ,hs⟩ := Geometric.choose_correct B hr
  exact ⟨ξ,he,fun _ hm p hp f hf =>
    ⟨Geometric.read_correct ξ hs hξ hm p hp f hf, Geometric.read_cost ξ hm f⟩⟩

end ECSolve.PaperRate

#print axioms ECSolve.PaperRate.correct
#print axioms ECSolve.PaperRate.optimum
#print axioms ECSolve.PaperRate.rate
#print axioms ECSolve.PaperRate.grouped_pool_rate
#print axioms ECSolve.PaperRate.interpolation_exceeds
#print axioms ECSolve.PaperRate.geometric_readout
#print axioms ECSolve.PaperRate.test_count_rate
#print axioms ECSolve.PaperRate.dyadic_count
#print axioms ECSolve.PaperRate.low_levels
#print axioms ECSolve.PaperRate.search_work
#print axioms ECSolve.PaperRate.search_of_charges

#print axioms ECSolve.ShortBox.box_correct
#print axioms ECSolve.Damping.evaluate_error
#print axioms ECSolve.HalfGrid.joint
#print axioms ECSolve.Shell.partition

#print axioms ECSolve.PaperRate.Admissible.admissible
#print axioms ECSolve.PaperRate.Admissible.first
#print axioms ECSolve.PaperRate.Admissible.search_work

#print axioms ECSolve.ShortBox.mem_shells
#print axioms ECSolve.ShortBox.layer_exists
#print axioms ECSolve.ShortBox.scheduled_box

#print axioms ECSolve.Voronoi.Metric.small_cover
#print axioms ECSolve.Voronoi.Metric.solve

#print axioms ECSolve.Voronoi.Metric.nearest_reduced
#print axioms ECSolve.Voronoi.Metric.calls_le
#print axioms ECSolve.Voronoi.Example.optimal

#print axioms ECSolve.Theta.sturm
#print axioms ECSolve.Theta.index_le
#print axioms ECSolve.ShortBox.Theta.finite_weights
#print axioms ECSolve.ShortBox.Theta.rotated_sum
#print axioms ECSolve.ShortBox.Theta.shell_weights
#print axioms ECSolve.ShortBox.Theta.law_from_binary
#print axioms ECSolve.ShortBox.Theta.finite_prime_weights

#print axioms ECSolve.ShortBox.Theta.cusps
#print axioms ECSolve.ShortBox.Theta.law_of_transform

#print axioms ECSolve.ShortBox.Theta.transforms
#print axioms ECSolve.ShortBox.Theta.common_weights
#print axioms ECSolve.ShortBox.Theta.shell_law
#print axioms ECSolve.ShortBox.Theta.prime_weights
#print axioms ECSolve.ShortBox.Theta.complex_box

#print axioms ECSolve.ShortBox.Lifted.readNode_correct
#print axioms ECSolve.ShortBox.Lifted.level_exists
#print axioms ECSolve.Gaussian.duplicate
#print axioms ECSolve.Gaussian.initial_dyadic
#print axioms ECSolve.Gaussian.Tables.restored
#print axioms ECSolve.Integration.row_cost
#print axioms ECSolve.Degree.scannedBoxes_correct
#print axioms ECSolve.ShortBox.Endpoint.sample_accuracy
#print axioms ECSolve.Damping.branch_error
#print axioms ECSolve.PaperRate.branch_budget
#print axioms ECSolve.ShortBox.Compressed.system_spec
#print axioms ECSolve.ShortBox.Compressed.weights_correct
#print axioms ECSolve.PaperRate.LiftedSearch.digit_data
#print axioms ECSolve.PaperRate.LiftedSearch.correct
#print axioms ECSolve.PaperRate.LiftedSearch.search_work
#print axioms ECSolve.ShortBox.WeightBounds.bounded_level
#print axioms ECSolve.ShortBox.Lifted.Signed.presentation_correct
#print axioms ECSolve.Gaussian.Eval.valid
#print axioms ECSolve.Integration.generator_spec
#print axioms ECSolve.Integration.scannedRow_spec
#print axioms ECSolve.Integration.table_spec
#print axioms ECSolve.ShortBox.Lifted.Signed.from_samples
#print axioms ECSolve.ShortBox.Selection.integral
#print axioms ECSolve.ShortBox.Selection.weights_correct
#print axioms ECSolve.Gaussian.Eval.imaginary_start
#print axioms ECSolve.ShortBox.Lifted.Signed.presented_rectangle
#print axioms ECSolve.Integration.prepared_spec
#print axioms ECSolve.ShortBox.Selection.constructed_size
#print axioms ECSolve.ShortBox.Selection.back_substitution
#print axioms ECSolve.ShortBox.Lifted.Signed.built_budget
#print axioms ECSolve.Gaussian.Phase.equations
#print axioms ECSolve.Gaussian.Phase.gram_recover
#print axioms ECSolve.Integration.finished_spec
#print axioms ECSolve.ShortBox.Lifted.Signed.cached_rectangle
#print axioms ECSolve.PaperRate.cached_branch_budget
#print axioms ECSolve.Integration.finished_bound
#print axioms ECSolve.PaperRate.LiftedSearch.run_spec
#print axioms ECSolve.ShortBox.Residual.system_safe
#print axioms ECSolve.ShortBox.Arithmetic.forward_ops
#print axioms ECSolve.ShortBox.Arithmetic.backward_ops
#print axioms ECSolve.Gaussian.Gram.split_quadratic
#print axioms ECSolve.Gaussian.Gram.gram_poisson
#print axioms ECSolve.PaperRate.finish_exceeds
#print axioms ECSolve.PaperRate.cubic_target
#print axioms ECSolve.NodeChoice.tuned_envelope_rate
#print axioms ECSolve.NodeChoice.choose_spec
#print axioms ECSolve.FineDigits.chart
#print axioms ECSolve.FineDigits.run_correct
#print axioms ECSolve.FineDigits.recoverable
#print axioms ECSolve.FineDigits.destination
#print axioms ECSolve.FineDigits.branch
#print axioms ECSolve.FineDigits.engine_valid
#print axioms ECSolve.FineDigits.fine_order_rate
#print axioms ECSolve.ShortBox.Lifted.product_bound
#print axioms ECSolve.FineDigits.cut_theta
#print axioms ECSolve.NoShift.tuned_envelope_rate
#print axioms ECSolve.Gaussian.Gram.recover
#print axioms ECSolve.Gaussian.Gram.Program.accurate
#print axioms ECSolve.Gaussian.Gram.Program.calls_le
#print axioms ECSolve.FineDigits.Newton.joint
#print axioms ECSolve.FineDigits.Slope.box_split
#print axioms ECSolve.Uniformizer.nonzero
#print axioms ECSolve.FineDigits.run_builder
#print axioms ECSolve.PaperRate.LiftedSearch.room_eventually
#print axioms ECSolve.PaperRate.LiftedSearch.fallback_trials
#print axioms ECSolve.Uniformizer.bounded_order
#print axioms ECSolve.Uniformizer.compute_spec
#print axioms ECSolve.Uniformizer.fine_budget
#print axioms ECSolve.Gaussian.Gram.Data.solve_error
#print axioms ECSolve.FineDigits.Newton.packed
#print axioms ECSolve.FineDigits.Newton.separated
#print axioms ECSolve.FineDigits.Slope.shell_widen
#print axioms ECSolve.FineDigits.Slope.shell_exponent
#print axioms ECSolve.ShortBox.Teich.recover_ok
#print axioms ECSolve.ShortBox.Teich.grid
#print axioms ECSolve.ShortBox.Teich.digit_proj
#print axioms ECSolve.ShortBox.Teich.from_samples
#print axioms ECSolve.ShortBox.Lifted.Grid.flatten
#print axioms ECSolve.ShortBox.Lifted.Grid.affine
#print axioms ECSolve.FineDigits.Signed.branch_sep
#print axioms ECSolve.Uniformizer.prepare_budget
#print axioms ECSolve.FineDigits.Newton.mixed_budget
#print axioms ECSolve.FineDigits.Newton.nodeFromTable_eq
#print axioms ECSolve.Gaussian.Gram.RatForm.evaluate_error
#print axioms ECSolve.ShortBox.Lifted.Level.field_mass
#print axioms ECSolve.ShortBox.Lifted.Grid.Free.direct_eq
#print axioms ECSolve.ShortBox.Teich.direct_digit
#print axioms ECSolve.ShortBox.Teich.direct_recover
#print axioms ECSolve.FineDigits.Newton.node_grid
#print axioms ECSolve.ShortBox.Lifted.Grid.mass_bound
#print axioms ECSolve.ShortBox.Lifted.Grid.decode
#print axioms ECSolve.Gaussian.Gram.RatForm.fast_evaluate_error
#print axioms ECSolve.Gaussian.Gram.RatForm.Basis.work
#print axioms ECSolve.FineDigits.Signed.cancel
#print axioms ECSolve.FineDigits.Newton.Formula.all_batch_budget
#print axioms ECSolve.ShortBox.Lifted.Grid.evaluate_eq
#print axioms ECSolve.Damping.aggregate_error
#print axioms ECSolve.ShortBox.Window.scheduled
#print axioms ECSolve.ShortBox.Window.contribution
#print axioms ECSolve.ShortBox.Window.quadratic
#print axioms ECSolve.ShortBox.Window.collect_eq
#print axioms ECSolve.FineDigits.Signed.field_amplitude
#print axioms ECSolve.FineDigits.Signed.readJet_eq
#print axioms ECSolve.FineDigits.Signed.evaluate_eq
#print axioms ECSolve.FineDigits.Signed.vector_samples
#print axioms ECSolve.FineDigits.Signed.ordered_branch
#print axioms ECSolve.FineDigits.Newton.Formula.grid_batch_budget
#print axioms ECSolve.Gaussian.Gram.RatForm.LLL.solve_source_low
#print axioms ECSolve.ShortBox.Window.joint_mass
#print axioms ECSolve.FineDigits.Signed.direct_eq
#print axioms ECSolve.ShortBox.Window.signed_error
#print axioms ECSolve.ShortBox.Window.Modes.result
#print axioms ECSolve.ShortBox.Window.gaussian_response
#print axioms ECSolve.FineDigits.Signed.Compress.tables_eq
#print axioms ECSolve.ShortBox.Window.branchCall_error
#print axioms ECSolve.ShortBox.Window.treeCall
#print axioms ECSolve.ShortBox.Window.precise
#print axioms ECSolve.ShortBox.Window.sample_error
#print axioms ECSolve.ShortBox.Lifted.Grid.compute_eq
#print axioms ECSolve.ShortBox.Window.estimate_error
#print axioms ECSolve.FineDigits.Sphere.run
#print axioms ECSolve.FineDigits.Sphere.isolated
#print axioms ECSolve.FineDigits.Sphere.run_spec
#print axioms ECSolve.FineDigits.Sphere.solver
#print axioms ECSolve.FineDigits.Sphere.scanAll_work
#print axioms ECSolve.FineDigits.Signed.Compress.solveSet_eq
#print axioms ECSolve.FineDigits.Sphere.adaptive_rate
#print axioms ECSolve.FineDigits.Sphere.correct
#print axioms ECSolve.FineDigits.Sphere.erase
#print axioms ECSolve.FineDigits.Sphere.fits_eventually
#print axioms ECSolve.ShortBox.Teich.RAM.unpack_jet
#print axioms ECSolve.FineDigits.Sphere.execute_correct
#print axioms ECSolve.FineDigits.Sphere.base_cost
#print axioms ECSolve.FineDigits.Sphere.exec_rate
#print axioms ECSolve.FineDigits.Sphere.calls_budget
#print axioms ECSolve.FineDigits.Sphere.call_rate
#print axioms ECSolve.FineDigits.Sphere.primary_steps
#print axioms ECSolve.FineDigits.Sphere.fallback_steps
#print axioms ECSolve.FineDigits.Sphere.packedExecute_correct
#print axioms ECSolve.FineDigits.Sphere.stages_calls
#print axioms ECSolve.FineDigits.Sphere.sample_budget
#print axioms ECSolve.FineDigits.Sphere.Binary.runtime
#print axioms ECSolve.FineDigits.Sphere.Binary.end_to_end
