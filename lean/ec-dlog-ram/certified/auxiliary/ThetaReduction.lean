import ThetaBox

/-!
# Termination of the theta reduction

`HasHKZ` concerns only a positive definite real Gram matrix. It gives a
unimodular change of basis, a triangular Gram decomposition and shortest
vectors in its successive projections. The first basis vector is placed
on the distinguished axis. There is no lower threshold on its length.

`stopping_step` supplies the missing threshold when the pivot is large.
For a small pivot it centers the real part by rounding and constructs
the next Poisson step. `finalBasis_of_hkz` terminates this construction
using the fixed column denominators and determinant growth. The output
is precisely the reduction data consumed by `ThetaBox.dyadic_box`.
The proof leaves the cost of finding the basis separate.
-/

noncomputable section

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Reduction through arbitrary positive definite real forms -/

variable {ι : Type*} [Fintype ι]

/-- The ordinary positive real quadratic-form condition. -/
def Definite (V : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, x ≠ 0 → 0 < qform V x

/-- A triangular representation with a shortest vector in each projection.
There is no stopping threshold or bound on entry sizes in this definition. -/
structure HKZRows (r : ℕ) (A : ℕ → ℕ → ℝ) : Prop where
  lower : ∀ i j, i < j → j < r → A i j = 0
  positive : ∀ i < r, 0 < A i i
  shortest : ∀ a < r, ∀ z : ℕ → ℤ, (∃ i ∈ Finset.Ico a r, z i ≠ 0) →
    (A a a)^2 ≤ projectedSq A a r z

def congruence (V : Matrix ι ι ℝ) (U : Matrix ι ι ℤ) : Matrix ι ι ℝ :=
  (realMat U)ᵀ * V * realMat U

def HasHKZ (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ V : Matrix (Axis ι) (Axis ι) ℝ, Vᵀ = V → Definite V →
    let r := Fintype.card (Axis ι)
    ∃ (U : Matrix (Axis ι) (Axis ι) ℤ) (A : ℕ → ℕ → ℝ) (e : Fin r ≃ Axis ι),
      IsUnit U.det ∧ HKZRows r A ∧
      e ⟨0,Fintype.card_pos⟩ = .inl () ∧
      (congruence V U).submatrix e e = rows A r * (rows A r)ᵀ

lemma HKZRows.pivot {r : ℕ} {A : ℕ → ℕ → ℝ} (h : HKZRows r A) (hr : 0 < r) :
    (rows A r * (rows A r)ᵀ) ⟨0,hr⟩ ⟨0,hr⟩ = A 0 0 ^ 2 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem ⟨0,hr⟩ (Finset.mem_univ _)]
  · exact (pow_two _).symm
  · intro j _ hj
    have hj' : 0 < j.val := Nat.pos_of_ne_zero (fun he => hj (Fin.ext he))
    simp [rows,h.lower 0 j.val hj' j.isLt]

lemma HKZRows.stop {r : ℕ} {A : ℕ → ℕ → ℝ} (h : HKZRows r A) (hr : 0 < r)
    (hu : 1/2 ≤ A 0 0 ^ 2) : ReducedRows r A := by
  refine ⟨h.lower,h.positive,fun _ => ?_,h.shortest⟩
  rw [show 1 / Real.sqrt 2 = Real.sqrt (1/2) by rw [Real.sqrt_div (by norm_num),Real.sqrt_one]]
  exact Real.sqrt_le_iff.mpr ⟨(h.positive 0 hr).le,hu⟩

omit [Fintype ι] in
lemma decompose {K : Type*} {T : Matrix (Axis ι) (Axis ι) K} (hs : Tᵀ = T) :
    ∃ z t W, T = period z t W := by
  refine ⟨T (.inl ()) (.inl ()),fun i => T (.inr i) (.inl ()),
    Matrix.of (fun i j => T (.inr i) (.inr j)),?_⟩
  ext i j
  cases i <;> cases j
  · rfl
  · rename_i j
    exact (congrArg (fun M : Matrix (Axis ι) (Axis ι) K => M (.inl ()) (.inr j)) hs).symm
  · rfl
  · rfl

def centerMatrix (T : Full ι) : Matrix (Axis ι) (Axis ι) ℤ :=
  Matrix.of fun i j => round (T i j).re

omit [Fintype ι] in
lemma center_symm {T : Full ι} (h : Tᵀ=T) : (centerMatrix T)ᵀ=centerMatrix T := by
  ext i j
  have he : T j i = T i j := congrArg (fun M => M i j) h
  simp [centerMatrix,he]

omit [Fintype ι] in
lemma centered (T : Full ι) (i j : Axis ι) :
    |((T - complexMat (centerMatrix T)) i j).re| ≤ 1/2 := by
  rw [Matrix.sub_apply,Complex.sub_re,complex_entry,Complex.intCast_re]
  exact abs_sub_round _

omit [Fintype ι] in
lemma center_im (T : Full ι) (i j : Axis ι) :
    ((T - complexMat (centerMatrix T)) i j).im = (T i j).im := by
  rw [Matrix.sub_apply,Complex.sub_im,complex_entry,Complex.intCast_im,sub_zero]

variable [DecidableEq ι]

lemma integral_basis_step {T₀ T M N : Full ι} {k : ℕ} (h : Chain T₀ k T M N)
    (U : Matrix (Axis ι) (Axis ι) ℤ) (hu : IsUnit U.det) :
    Chain T₀ k ((complexMat U)ᵀ * T * complexMat U)
      ((complexMat U)ᵀ * M) ((complexMat U)⁻¹ * N) := by
  have hi : (complexMat U)⁻¹ = complexMat U⁻¹ := by
    apply Matrix.inv_eq_right_inv
    change ((Int.castRingHom ℂ).mapMatrix U) * ((Int.castRingHom ℂ).mapMatrix U⁻¹) = 1
    rw [← map_mul,mul_nonsing_inv _ hu,map_one]
  apply Chain.basis _ h (det_unit_complex U hu) (complexMat_real U)
    (fun _ _ => Gaussian.intCast _)
  rw [hi]
  exact fun _ _ => Gaussian.intCast _

theorem further_step {T₀ T M N : Full ι} {k : ℕ} (h : Chain T₀ k T M N)
    (hs : Tᵀ=T) (hp : Pos T) (ht : (T (.inl ()) (.inl ())).im < 1/2) :
    ∃ T' M' N', Chain T₀ (k+1) T' M' N' := by
  have hh := complexMat_symmetric.mpr (center_symm hs)
  have hr := (complexMat_real (centerMatrix T)).trans hh
  have hb := Chain.shift (complexMat (centerMatrix T)) h hh hr (fun _ _ => Gaussian.intCast _)
  have hu := hp.shift (centerMatrix T)
  have hs' : (T-complexMat (centerMatrix T))ᵀ = T-complexMat (centerMatrix T) := by
    rw [transpose_sub,hs,hh]
  have hl := centered T (.inl ()) (.inl ())
  rw [← center_im T (.inl ()) (.inl ())] at ht
  obtain ⟨z,t,W,he⟩ := decompose hs'
  rw [he] at hb hu hl ht
  exact ⟨_,_,_,Chain.poisson z t W hb (pivot_positive hu) ht hl⟩

theorem stopping_step (h : HasHKZ ι) {T₀ T M N : Full ι} {k : ℕ}
    (hc : Chain T₀ k T M N) (hs : Tᵀ=T) (hp : Pos T) :
    (∃ T' M' N', Chain T₀ k T' M' N' ∧ Reduced T') ∨
    ∃ T' M' N', Chain T₀ (k+1) T' M' N' := by
  have hi : (imPart T)ᵀ = imPart T := by rw [imPart,← Matrix.transpose_map,hs]
  obtain ⟨U,A,e,hu,hA,he,hg⟩ := h (imPart T) hi hp
  let S := (complexMat U)ᵀ * T * complexMat U
  have hS := integral_basis_step hc U hu
  have hG : (imPart S).submatrix e e =
      rows A (Fintype.card (Axis ι)) * (rows A (Fintype.card (Axis ι)))ᵀ := by
    rw [show imPart S = congruence (imPart T) U from im_congruence T U]
    exact hg
  have hr : 0 < Fintype.card (Axis ι) := Fintype.card_pos
  by_cases ht : 1/2 ≤ A 0 0 ^ 2
  · exact .inl ⟨_,_,_,hS,e,A,hA.stop hr ht,hG⟩
  · have hh := hA.pivot hr
    rw [← hG,Matrix.submatrix_apply,he] at hh
    exact .inr (further_step hS (basis_symm _ _ hs) (hp.basis U hu)
      (show (imPart S) (.inl ()) (.inl ()) < 1/2 from hh.trans_lt (lt_of_not_ge ht)))

/-- Termination follows from the column-denominator bound. There is no
complexity hypothesis on the choice of unimodular basis. -/
theorem finalBasis_of_hkz (h : HasHKZ ι) (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    {m : ℕ} (hm : 0 < m) {b : Axis ι → ℕ} (hb : ∀ i, 0 < b i)
    {K : Axis ι → ℕ} (c : Smoothing.Plan K) : Nonempty (FinalBasis A m b c) := by
  let cap := Nat.log 2 ((∏ i, m*b i^2)^2)
  let T₀ := initial A m b (codes c)
  have limited {k : ℕ} {T M N : Full ι} (hc : Chain T₀ k T M N) : k ≤ cap :=
    Nat.le_log_of_pow_le (by decide)
      (initial_step_count A hs m b (codes c) hm hb (codes_pos c) hc)
  have aux (L : ℕ) : ∀ k T M N, cap < k+L → Chain T₀ k T M N → Nonempty (FinalBasis A m b c) := by
    induction L with
    | zero =>
      intro k T M N hk hc
      have := limited hc
      omega
    | succ L ih =>
      intro k T M N hk hc
      obtain ⟨_,_,hv⟩ := transport hc (initial_symm _ hs _ _ _)
        (initial_pos _ _ _ _ hb (codes_pos c))
      rcases stopping_step h hc hv.symm hv.pos with ⟨S,R,Q,h₁,h₂⟩|⟨S,R,Q,h₁⟩
      · exact ⟨⟨k,S,R,Q,h₁,h₂⟩⟩
      · exact ih (k+1) S R Q (by omega) h₁
  exact aux (cap+1) 0 T₀ T₀ 1 (by omega) .start

end BinaryEC.ThetaBox
