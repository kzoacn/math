import ECSolve.Wire
import ECSolve.AlgorithmBits
import ECSolve.NormalizeDegree

/-!
# End-to-end reductions to one explicit numerical program

The order and logarithm are both obtained from one algorithm. The two
tape theorems below separately consider emitting the logarithm alone
and emitting the order as well. No computational procedure for the
classical function addOrderOf is used.
-/

namespace ECSolve.Algorithm
open Primary Specification TraceCRT.BinaryPT Turing

theorem period_minimal (D : CurveInput) :
    IsLeast {m : ℕ | 0 < m ∧ m • D.P = 0} (run D).1 := by
  rw [period D]
  obtain ⟨hn,_,h⟩ := Count.annihilator_spec D
  exact ⟨⟨addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨_,hn,h D.P⟩),addOrderOf_nsmul_eq_zero _⟩,
    fun _ hm => addOrderOf_le_of_nsmul_eq_zero hm.1 hm.2⟩

theorem pair_correct (D : CurveInput) : correctPair D (run D).1 (run D).2 :=
  ⟨period_minimal D,correct D⟩

theorem pair_program (h : Scalar.PolynomialSolver Gauss.solve) :
    P scaledWord run :=
  run_program (Normalize.Bits.degree_cost h)

theorem log_program (h : Scalar.PolynomialSolver Gauss.solve) :
    P scaledWord result :=
  (pair_program h).snd

theorem search_tape (h : P scaledWord result) :
    ∃ k : ℕ, SearchAt (2 * max 1 (k : ℝ)) := by
  obtain ⟨a,s,k,M,t,hM,hc,he⟩ := h.oneTape_subexponential q_program encoded_width
  exact ⟨k,a,s,M,t,⟨hc,he⟩,fun D => ⟨result D,correct D,read_tape (hM D)⟩⟩

theorem pair_tape (h : P scaledWord run) :
    ∃ k : ℕ, OrderAndSearchAt (2 * max 1 (k : ℝ)) := by
  obtain ⟨a,s,k,M,t,hM,hc,he⟩ := h.oneTape_subexponential q_program encoded_width
  exact ⟨k,a,s,M,t,⟨hc,he⟩,fun D => ⟨(run D).1,(run D).2,pair_correct D,read_both (hM D)⟩⟩

theorem search_multi (h : P scaledWord result) :
    ∃ s k : ℕ, ∃ δ : MultiTape.Control (Fin (s+1)), ∃ t : ℕ → ℕ,
      rate t (max 1 (k : ℝ)) ∧ ∀ D : CurveInput, ∃ z : Option ℕ,
        Specification.correct D z ∧ MultiTape.Within δ (input D) (output z) (t D.q) := by
  obtain ⟨s,k,δ,t,hδ,hc,he⟩ := h.multiTape_subexponential q_program encoded_width
  refine ⟨s,k,δ,t,⟨hc,he⟩,fun D => ⟨result D,correct D,?_⟩⟩
  rw [input_eq,output_eq]
  exact hδ D

theorem pair_multi (h : P scaledWord run) :
    ∃ s k : ℕ, ∃ δ : MultiTape.Control (Fin (s+1)), ∃ t : ℕ → ℕ,
      rate t (max 1 (k : ℝ)) ∧ ∀ D : CurveInput, ∃ r : ℕ, ∃ z : Option ℕ,
        correctPair D r z ∧ MultiTape.Within δ (input D) (pair (number r) (output z)) (t D.q) := by
  obtain ⟨s,k,δ,t,hδ,hc,he⟩ := h.multiTape_subexponential q_program encoded_width
  refine ⟨s,k,δ,t,⟨hc,he⟩,fun D => ⟨(run D).1,(run D).2,pair_correct D,?_⟩⟩
  rw [input_eq,pair_output_eq]
  exact hδ D

end ECSolve.Algorithm
