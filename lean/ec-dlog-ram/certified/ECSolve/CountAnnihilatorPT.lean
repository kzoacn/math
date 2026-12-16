import ECSolve.CountAnnihilator
import ECSolve.CountDensePT
import ECSolve.TraceReadPT
import ECSolve.TraceCRTStack
import ECSolve.PrimarySize

/-!
# A uniform binary machine for a positive elliptic-curve annihilator

The program computes the torsion polynomials and all residues itself.
The time bound uses the bit length of the field size and covers the
given polynomial presentation, curve data, and both point coordinates.
-/

namespace ECSolve.Count

open WeierstrassCurve Primary TraceCRT BinaryPT StackVM

section Uniform

variable {I : Type} {X : I → Tree} {K : I → Type}
  [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
  {W : ∀ i, Affine (K i)} {q ℓ : I → ℕ}

theorem residue_pt (hk : PField X K) (hw : P X W) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (hq : P X q) (hl : P X ℓ) (hs : Small X ℓ) :
    P X (fun i => residue (W i) (q i) (ℓ i)) :=
  hk.traceResidueTotal hw hq hl hs (torsionDense_pt hk hw hΔ hl hs)

theorem recover_pt (hk : PField X K) (hw : P X W) (hΔ : ∀ i, (W i).Δ ≠ 0) (hq : P X q) :
    P X (fun i => recover (W i) (q i)) := by
  apply hq.traceRecover (f := fun i => residue (W i) (q i))
  intro J Y σ hσ l hl hp
  have hs : Small Y l := (hq.pull hσ).traceEndpoint_small.mono fun j =>
    (mem_requests.mp (hl j)).1
  exact residue_pt (hk.pull hσ) (hw.pull hσ) (fun j => hΔ (σ j)) (hq.pull hσ) hp hs

end Uniform

theorem annihilator_pt : P CurveInput.word annihilator := by
  have h := InputBits.presentation InputBits.input
  exact recover_pt (InputBits.field h) (InputBits.curve InputBits.input)
    (fun i => i.smooth) (InputBits.order h)

/-- A finite controller outputs the binary encoding and preserves the
caller's stack suffixes. Its exponent is independent of the field. -/
theorem annihilator_machine :
    ∃ m : Machine, ∃ d : ℕ, ∀ (D : CurveInput) (s a : Word),
      m.Runs (io (D.word.bits ++ s) a) (io ((encode (annihilator D)).bits ++ s) a)
        ((D.q.size + 3)^d) := by
  let Y (D : CurveInput) := encode D.q
  have hw : Small Y (fun D => D.word.width) := by
    have h := ((Small.const Y 42).mul (Small.width Y)).add (Small.const Y 23)
    apply h.mono
    intro D
    unfold Y
    rw [width_encode_nat]
    have := D.width_le
    omega
  obtain ⟨m,k,hm⟩ := annihilator_pt.bitMachine
  obtain ⟨d,hd⟩ := hw.cap k
  exact ⟨m,d,fun D s a => (hm D s a).mono (hd D)⟩

/-- The output specification and the bound on individual local transitions
refer to the same integer. -/
theorem annihilator_steps :
    ∃ m : Machine, ∃ d : ℕ, ∀ D : CurveInput, ∃ n : ℕ,
      (0 < n ∧ n ≤ 2*(D.q+1) ∧ ∀ P : D.W.Point, n • P = 0) ∧
      m.step^[((D.q.size+3)^d)] (some m.start,io D.word.bits []) = (none,io (encode n).bits []) := by
  obtain ⟨m,d,hm⟩ := annihilator_machine
  refine ⟨m,d,fun D => ⟨annihilator D,annihilator_spec D,?_⟩⟩
  simpa only [List.append_nil] using (hm D [] []).iterate

end ECSolve.Count
