import ECSolve.PaperSphereCallsCharge
import ECSolve.PaperSphereWeightRaw
noncomputable section
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Digits Primary ShortBox Lifted Grid Finset Windows Signed.Compress
open Newton.Formula (Coset)
open scoped Classical
variable {A m g k V B a lo hi J : ℕ}
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Window
open Real PaperRate TraceCRT.BinaryPT
section
variable (l : Weights A m) (J B : ℕ) (c : Coset m g) (w : Fin k → Interval)
  (F : Row (Newton.Formula.axes a m g) k) (Q : Quad (Newton.Formula.axes a m g))
  (ℓ s M h : ℕ)

def gridCharge (i : Damping.Frequency (scales l V J g)) :=
  Window.executeCharge (rowSquares (scales l V J g) (SphereGrid.rows a B c) s)
    ((Q.scale ((h:ℚ)/(ℓ-1:ℕ))).add (rowPhase (scales l V J g) (SphereGrid.rows a B c) i))
    F w M (bits A m V J g a)

theorem grid_charge (u v : ℕ) :
    ∃ b, ∀ {n A m g k V a : ℕ}
    (l : Weights A m) (J B : ℕ) (c : Coset m g) (w : Fin k → Interval)
    (F : Row (Newton.Formula.axes a m g) k) (Q : Quad (Newton.Formula.axes a m g))
    (ℓ s M h : ℕ) (x : Variables a m g → Fin k → ℤ) (P : Variables a m g → ℤ),
    1 ≤ s → (∀ y j, (F j).eval (embed y) = x (equiv a m g y) j) →
    (∀ y, Q.eval (embed y) = P (equiv a m g y)) →
    ∀ i : Damping.Frequency (scales l V J g), 1 < n → k ≤ PaperRate.dimension n+1 →
    let t := bits A m V J g a
    let e := Damping.exponent w M t
    e+1 ≤ v*ceilSqrt n → rank a m g k e ≤ v*ceilSqrt n →
    RawLimit (rowSquares (scales l V J g) (SphereGrid.rows a B c) s)
      ((Q.scale ((h:ℚ)/(ℓ-1:ℕ))).add (rowPhase (scales l V J g) (SphereGrid.rows a B c) i))
      F w M t (overhead u n) →
    gridCharge (V:=V) l J B c w F Q ℓ s M h i ≤ gaussianCalls w M t * overhead b n := by
  obtain ⟨b,hb'⟩ := charge_uniform u v
  refine ⟨b,?_⟩
  intro n A m g k V a l J B c w F Q ℓ s M h x P hs hx hq i hn' hk t e he hr hlim
  let u := oscillation P (ExactNode.root ℓ) h
  have hn (y) : ‖u y‖ ≤ 1 := by
    simp [u,oscillation,root_phase,Window.factor,decay,wave_norm]
  obtain ⟨hm,hb⟩ := mass_bound l V J B c u hn
  have ht : π ≤ π*s := le_mul_of_one_le_right pi_pos.le (by exact_mod_cast hs)
  have hu (y) : ‖Damping.integrand (scales l V J g) (π*s) (norms B c) u i y‖ ≤
      Damping.mass (scales l V J g) π (norms B c) u y := by
    refine (Damping.integrand_bound _ _ _ _ (pi_pos.le.trans ht) i y).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
      (Damping.energy_nonneg _ _))
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu hm
  refine hb' _ _ _ _ hn' hk he hr hlim (row_nonneg _ _ _) (equiv a m g) _ x ha
    ((ha.tsum_le_tsum hu hm).trans hb) ?_ hx
  intro v
  rw [integrand_factor _ i (norms B c) u s (equiv a m g v) _ _ (root_phase ℓ h (P (equiv a m g v))),
    energy_eq _ _ _ _ (rows_eq B c v),Quad.eval_add,Quad.eval_scale,hq,
    row_phase_eq _ _ _ _ (rows_eq B c v),zero_add]
  simp only [Rat.cast_div,Rat.cast_natCast]
end
open Teich Newton.Formula Signed PaperRate.LiftedSearch

variable (T : CurveInput) (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T))
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level (Sphere.A T) m) (σ : Fin (Edge.quotientCount w j.val) → Bool)
    (c : Coset m (2*Sphere.depth T)) (lo hi J : ℕ) {ℓ : ℕ} [Fact ℓ.Prime]
    (b : SlotsFor (LiftedSearch.width T) m (Sphere.depth T) → ZMod ℓ)

def sharedCharge :=
  if hlt : lo < hi then
    if ∀ i, b i ≠ 0 then
      let a := LiftedSearch.width T
      let A := Sphere.A T
      let M := Sphere.truncation T
      let V := Signed.radius A m (Sphere.top T)
      let g := Sphere.depth T
      let z := scales (Grid.reduced l ℓ) V J (2*g)
      let s := gridPrecision A m V J (radix T) a (2*g) ℓ
      let F := Signed.Compress.forms w j r L σ c a A M
      let Q := Signed.Compress.phase (Signed.Compress.limit (Sphere.size T) A m (Sphere.top T))
        (RAM.addresses a (Newton.Formula.axes a m (2*g))) b
      let x := request T w j l J ℓ hlt
      ∑ h : Fin (ℓ-1), ∑ i : Damping.Frequency z,
        gridCharge (V:=V) (Grid.reduced l ℓ) J (radix T) c x.1 (augmentRow (radix T) F)
          Q ℓ s x.2.1 h i
    else 0
  else 0

theorem shared_charge_le (p : ℕ) : ∃ v, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level (Sphere.A T) m) (σ : Fin (Edge.quotientCount w j.val) → Bool)
    (c : Coset m (2*Sphere.depth T)) {lo hi J ℓ : ℕ} [Fact ℓ.Prime]
    (b : SlotsFor (LiftedSearch.width T) m (Sphere.depth T) → ZMod ℓ),
    2 < bitSpan T.q → hi ≤ 2^bitSpan T.q →
    J ≤ Sphere.radius (radix T) (LiftedSearch.width T) → ℓ ≤ overhead p (bitSpan T.q) →
    sharedCharge T w j r L l σ c lo hi J b ≤
      sharedCalls w j l (Sphere.truncation T) (Sphere.top T) (radix T) lo hi J b *
      overhead v (bitSpan T.q) := by
  obtain ⟨u,hu⟩ := raw_limit p
  obtain ⟨t,s,k,hk⟩ := fits p
  obtain ⟨v,hv⟩ := grid_charge u (k+(189+240*s))
  refine ⟨v,?_⟩
  intro T w j r m L l σ c lo hi J ℓ _ b hn hh hJ hℓ
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  have hdim := Signed.dimension r L
  have hm : m ≤ 7*(input T).d := by omega
  unfold sharedCharge sharedCalls
  split
  next hlt =>
    split
    · simp only [decodeCalls,sum_mul]
      refine sum_le_sum fun h _ => sum_le_sum fun i _ => ?_
      have hf := hk T l w j hn hm hJ hℓ ((Nat.sub_le hi lo).trans hh) hlt
      have hr := request_rank T w j l J hlt hm hf
      have hl := hu T w j r L l σ c b hJ hℓ hn hh hlt h h.isLt i
      refine hv _ _ _ _ _ _ _ _ _ _ _
        (augment (radix T) (Signed.Compress.read w j r L σ c (Sphere.A T) (Sphere.truncation T)))
        (Weighted.logPhase b (exponents (Signed.Compress.limit (Sphere.size T) (Sphere.A T) m (Sphere.top T)))) ?_ ?_ ?_ i (bitSpan_gt_one T.q)
        (Nat.succ_le_succ hq) (hf.2.2.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
        (hr.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) hl
      · unfold gridPrecision Damping.precision; omega
      · exact augmentRow_eq _ _ _ (Signed.Compress.forms_eq w j r L σ c _ _)
      · exact Signed.Compress.phase_eq _ _ b
    · exact Nat.zero_le _
  · exact Nat.zero_le _
end ECSolve.FineDigits.SphereGrid
