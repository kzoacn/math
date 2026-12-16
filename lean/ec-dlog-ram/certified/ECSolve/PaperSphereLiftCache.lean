import ECSolve.PaperSphereLift
import ECSolve.PaperSphereCRT

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset ECIdentity FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits
variable (B : Presentation) {a m g d : ℕ}

def cacheWork (r slots cosets : ℕ) :=
  cosets * tariff slots (reductionWork r slots cosets)

/-- Include one lookup vector per sample in SphereOuter.sample,
including all cosets that fail the admissibility check. -/
def reductionCharge (S : Finset ℕ)
    (t : Coset m (2*g) → Fin (d+1) → Address a (axes a m (2*g)) → Word) :=
  ∑ i : Fin (d+1), ∑ ℓ ∈ S, ∑ j : Fin (ℓ-1), ∑ c : Coset m (2*g),
    (cacheBases B (m := m) (g := g) ℓ ((j.val+1 : ℕ) : ZMod ℓ) (t c i)).cost

theorem reduction_le (S : Finset ℕ)
    (t : Coset m (2*g) → Fin (d+1) → Address a (axes a m (2*g)) → Word) :
    reductionCharge B S t ≤ ((d+1) * ∑ ℓ ∈ S, ℓ*(ℓ-1)) *
      cacheWork B.degree (dimCount a (axes a m (2*g))) (2^axisCount m (2*g)) := by
  conv_rhs => rw [mul_assoc,← Fintype.card_fin (d+1),← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun ℓ _ => ?_
  let C := cacheWork B.degree (dimCount a (axes a m (2*g))) (2^axisCount m (2*g))
  have ht : ℓ-1 ≤ ℓ*(ℓ-1) := by cases ℓ with
    | zero => simp
    | succ ℓ => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  apply le_trans _ (Nat.mul_le_mul_right C ht)
  conv_rhs => rw [← Fintype.card_fin (ℓ-1),← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => ?_
  unfold C cacheWork
  conv_rhs => rw [← Fintype.card_fin (2^axisCount m (2*g)),Fintype.card_congr (cosetOrder m (2*g)),
    ← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun c _ => ?_
  rw [card_univ,← Fintype.card_congr (cosetOrder m (2*g)),Fintype.card_fin]
  unfold cacheBases
  exact byOrder_cost _ _ fun _ => le_rfl

theorem cache_low {r s c : ℕ → ℕ → ℕ} (hr : Low r) (hs : Low s) (hc : Low c) :
    Low (fun i n => cacheWork (r i n) (s i n) (c i n)) := by
  have h := Low.const 1
  exact hc.mul (low_tariff hs ((((Low.const 128).mul ((hr.add h).pow 2)).mul
    (hs.add h)).mul (hc.add h)))

theorem reduction_budget : ∃ b, ∀ (T : CurveInput)
    (w : Digits.Word (input T).B (input T).d) (j : Edge.Step w)
    (q : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m)
    (t : Coset m (2*Sphere.depth T) → Fin (Sphere.degree T+1) →
      Address (LiftedSearch.width T) (axes (LiftedSearch.width T) m (2*Sphere.depth T)) → Word),
    let B := (oddInput T).presentation
    let S := SphereCRT.primes B w j q L (Sphere.A T) (radix T) (LiftedSearch.width T)
      (Sphere.top T)
    reductionCharge B S t ≤ overhead b (bitSpan T.q)*Sphere.Y (bitSpan T.q)^2 := by
  obtain ⟨a,ha⟩ := SphereCRT.fits
  obtain ⟨b,hb⟩ := SphereCRT.phase_count
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have h (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  obtain ⟨c,hc⟩ := cache_low hn (h a) (h 168)
  refine ⟨b+c,?_⟩
  intro T w j q m L t B S
  let n := bitSpan T.q
  have hcos : 2^axisCount m (2*Sphere.depth T) ≤ overhead 168 n := by
    rw [← Fintype.card_fin (2^axisCount m (2*Sphere.depth T)),
      Fintype.card_congr (cosetOrder m (2*Sphere.depth T))]
    exact coset_budget j q L (dim_bound n) (Sphere.depth_bound T)
  have h₁ : B.degree ≤ n := (input_size T).1
  have h₂ := (ha T w j q L).slots
  apply (reduction_le B S t).trans
  conv_rhs => rw [show overhead (b+c) (bitSpan T.q) = overhead b n * overhead c n from pow_add ..,
    mul_right_comm]
  refine Nat.mul_le_mul (hb T w j q L) (le_trans ?_ (hc 0 n (bitSpan_gt_one _)))
  dsimp only
  unfold cacheWork tariff reductionWork
  gcongr

end ECSolve.ShortBox.Teich.RAM
