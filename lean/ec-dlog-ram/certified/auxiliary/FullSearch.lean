import ThetaBox

/-!
# Completeness of the reference ellipsoid search

The strengthened enumeration theorem retains the two directions of the
membership test at the reference center. On each rectangle the geometric
condition and the modular certificates then suffice for accuracy at every
constant phase. The choice of transport for each plan can be fixed before
choosing the integer search and all per-site certificates.
-/

noncomputable section

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson BinaryEC.Enumeration MeasureTheory
open scoped BigOperators Real

variable {ι α ξ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ξ]
  {T : Matrix ι ι ℂ} {q : (α → ℝ) → State ι}
  {t u : (α → ℝ) → ξ → ℝ} {P n p : ℕ} {B m : ℝ}

/-- The shared search returns exactly the closed reference ellipsoid,
including its boundary. The same set has a uniform tail bound on the cube. -/
theorem Region.enumerate_full (h : Region T q t u P) (hr : Reduced T)
    (hb : Budget n p (Fintype.card ι) B m P) :
    ∃ K : Finset (ι → ℤ), Search T (q 0) n p B m P K ∧
      (∀ y, y ∈ K ↔ ell T (q 0) y ≤ 70^2*(P:ℝ)) ∧
      (∀ x ∈ Set.Icc (0:α → ℝ) 1, ‖(∑' y, site T q t u y x) -
        ∑ y ∈ K, site T q t u y x‖ ≤ (2:ℝ)^(-(P:ℝ))) := by
  obtain ⟨e,A,hA,hG⟩ := hr
  let r := Fintype.card ι
  obtain ⟨V,c,hV,hc⟩ := rational_data e h.rational h.family
  let M := radiusCode n p r B m
  let data := IntData.fromRationals V c M
  obtain ⟨H,hH⟩ := IntData.inputBound_exists V c M
  have hen := integer_enumeration hA (hV.trans hG) hb.dim hb.n_pos hb.p_pos hb.sides hb.denom hH
  rw [← hb.value] at hen
  obtain ⟨hmem,hcard,hcount,hvis,_,htail⟩ := hen
  let K := (data.search r).map (indexEquiv e).toEmbedding
  have hm : (70 * Real.sqrt (P:ℝ))^2 = 70^2*(P:ℝ) := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨K,⟨e,V,c,hV,hc,rfl,?_,hcount,hvis,?_⟩,?_,?_⟩
  · rw [show K.card = (data.search r).card from Finset.card_map _]
    exact hcard
  · intro E hE
    exact (integer_enumeration hA (hV.trans hG) hb.dim hb.n_pos hb.p_pos hb.sides
      hb.denom hE).2.2.2.2.1
  · intro y
    obtain ⟨v,rfl⟩ := (indexEquiv e).surjective y
    have hv : v ∈ data.search r ↔ ell T (q 0) (indexEquiv e v) ≤ 70^2*(P:ℝ) := by
      rw [← length_pull, ← hm, ← hV, ← hc]
      exact hmem v
    rw [← hv]
    constructor
    · intro hx
      obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hx
      have he' : w = v := (indexEquiv e).injective he
      exact he' ▸ hw
    · intro hx
      exact Finset.mem_map.mpr ⟨v,hx,rfl⟩
  · intro x hx
    have ht := htail ((q x).a ∘ e)
    rw [hc,hV] at ht
    have hd : Real.sqrt (Enumeration.form ((imPart T).submatrix e e)
        ((q x).a ∘ e - (q 0).a ∘ e)) ≤ 33 * Real.sqrt (P:ℝ) := by
      change Real.sqrt (Enumeration.form ((imPart T).submatrix e e)
        (((q x).a - (q 0).a) ∘ e)) ≤ _
      rw [form_pull]
      exact h.movement x hx
    have ha := (ht hd (fun v => 2*π*angle T (q x) (indexEquiv e v))).2.2
    have he (v : Point r) := point_pull e T (q x) v
    unfold realIndex at he
    simp only [he] at ha
    have hw : ‖(Real.exp (-π*fine (t x) (u x)) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (fine_nonneg _ _)
    simp only [site,tsum_mul_left,← Finset.mul_sum,← mul_sub,norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hw)
    rw [← (indexEquiv e).tsum_eq]
    unfold K
    rw [Finset.sum_map]
    exact ha

variable [Fintype α] [DecidableEq α]

/-- The error estimate applies to any values with per-site certificates
on the full ellipsoid. There is no prior numerical accuracy hypothesis. -/
theorem Region.error_of_full (h : Region T q t u P) (hr : Reduced T)
    (hb : Budget n p (Fintype.card ι) B m P)
    {K : Finset (ι → ℤ)} {z : (ι → ℤ) → ℂ} {N : ℕ}
    (hk : ∀ y, y ∈ K ↔ ell T (q 0) y ≤ 70^2*(P:ℝ))
    (hz : ∀ y ∈ K, Certificate (siteExponent T q t u y) (piApprox P) P N (1/2^(50*P)) (z y)) :
    ‖regionIntegral T q t u - recovered T (q 0) K z‖ ≤ 2*(2:ℝ)^(-(P:ℝ)) := by
  obtain ⟨S,hS,hmem,ht⟩ := h.enumerate_full hr hb
  have he : S = K := Finset.ext fun y => (hmem y).trans (hk y).symm
  subst S
  have h₁ := h.integral_tail ht
  have h₂ := retained_total hz hb.pos hS.count
  rw [two_mul,← dist_eq_norm_sub]
  rw [← dist_eq_norm_sub] at h₁ h₂
  exact (dist_triangle _ _ _).trans (add_le_add h₁ h₂)

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Matrix (Axis ι) (Axis ι) ℤ} {m n p P B : ℕ}
  {a : Axis ι → ℤ} {b K : Axis ι → ℕ} {c : Plan K} {l : Axis ι → ℝ}
  {R : FinalBasis A m b c} {v : Indices (Axis ι)} {r : Run R}

/-- Every lattice point in the closed ellipsoid of the reference center
is selected in this rectangle. The converse is Cell.retained. -/
def Cell.Complete (s : Cell r n p P B a l v) : Prop :=
  let Δ := spacing P (Fintype.card (Axis ι))
  ∀ y, ell R.T (r.states a l Δ v 0) y ≤ 70^2*(P:ℝ) → y ∈ s.sites

theorem Cell.Complete.mem_iff {s : Cell r n p P B a l v} (hs : s.Complete) (y : Axis ι → ℤ) :
    let Δ := spacing P (Fintype.card (Axis ι))
    y ∈ s.sites ↔ ell R.T (r.states a l Δ v 0) y ≤ 70^2*(P:ℝ) :=
  ⟨s.retained y,hs y⟩

theorem Cell.automatic {s : Cell r n p P B a l v} (hc : s.Complete)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (hl : ∀ i, QReal (l i)) (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hv : v ∈ rectangles P c) (d : ℝ) :
    ‖exactCell P A m a b l d c v - s.value d‖ ≤ allowance P := by
  have he := (r.region a hs hb hl h hv).error_of_full R.reduced h hc.mem_iff s.modular
  rw [exactCell,r.kept_eq hs a hb hB l d (spacing_pos h.dim h.big) (valid_of_mem hv)]
  dsimp only [Cell.value]
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (factor_bound h hB r.norm c d) he (norm_nonneg _) (by positivity)

variable {D : ∀ c : Plan (depth P b), FinalBasis A m b c}

/-- Completeness is geometric and uniform over all retained rectangles. -/
def Data.Complete (w : Data n p P B a l D) : Prop :=
  ∀ (c : Plan (depth P b)) (v : ↥(rectangles P c)),
    let Δ := spacing P (Fintype.card (Axis ι))
    ∀ y, ell (D c).T ((w.run c).states a l Δ v.1 0) y ≤ 70^2*(P:ℝ) → y ∈ (w.cell c v).sites

theorem Data.automatic {w : Data n p P B a l D} (hw : w.Complete)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) : w.Accurate := by
  intro c v d
  exact Cell.automatic (s := w.cell c v) (hw c v) hs hb hB hl h v.2 d

/-- Fix a transport first. The full search selects the sites, and each
site in that search has a modular moment certificate. -/
theorem Run.full_cell (r : Run R) (a : Axis ι → ℤ) (hs : Aᵀ=A)
    (hb : ∀ i, 0 < b i) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) (hv : v ∈ rectangles P c) :
    ∃ s : Cell r n p P B a l v, s.Complete := by
  let Δ := spacing P (Fintype.card (Axis ι))
  have hreg := r.region a hs hb hl h hv
  obtain ⟨S,hS,hmem,_⟩ := hreg.enumerate_full R.reduced h
  have hex (y : Axis ι → ℤ) : ∃ z, y ∈ S →
      Certificate (siteExponent R.T (r.states a l Δ v) (fineAxis Δ c v true)
        (fineAxis Δ c v false) y) (piApprox P) P (2^22*P) (1/2^(50*P)) z := by
    by_cases hy : y ∈ S
    · obtain ⟨z,hz⟩ := hreg.retained_certificate ((hmem y).mp hy) le_rfl
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hm => (hy hm).elim⟩
  choose z hz using hex
  exact ⟨⟨S,z,hS,fun y => (hmem y).mp,hz⟩,fun y => (hmem y).mpr⟩

/-- The entire transport family is preserved when constructing the
complete data. Accuracy follows from the geometric membership condition. -/
theorem build_full (D : ∀ c : Plan (depth P b), FinalBasis A m b c)
    (a : Axis ι → ℤ) (hs : Aᵀ=A) (hb : ∀ i, 0 < b i)
    (hB : ∀ i, b i ≤ B) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) (runs : ∀ c, Run (D c)) :
    ∃ w : Data n p P B a l D, w.run = runs ∧ w.Complete ∧ w.Accurate := by
  choose cells hc using fun (c : Plan (depth P b)) (v : ↥(rectangles P c)) =>
    (runs c).full_cell a hs hb hl h v.2
  let w : Data n p P B a l D := ⟨runs,cells⟩
  have hw : w.Complete := hc
  exact ⟨w,rfl,hw,Data.automatic hw hs hb hB hl h⟩

/-- Completeness for arbitrary prescribed runs in the argument order of build. -/
theorem complete_of_runs (D : ∀ c : Plan (depth P b), FinalBasis A m b c)
    (a : Axis ι → ℤ) (hs : Aᵀ=A) (hb : ∀ i, 0 < b i)
    (hB : ∀ i, b i ≤ B) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) (runs : ∀ c, Run (D c)) :
    ∃ w : Data n p P B a l D, w.run = runs ∧ w.Complete := by
  obtain ⟨w,hw,hc,_⟩ := build_full D a hs hb hB hl h runs
  exact ⟨w,hw,hc⟩

end BinaryEC.ThetaBox
