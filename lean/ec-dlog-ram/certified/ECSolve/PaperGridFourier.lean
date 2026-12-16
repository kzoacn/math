import ECSolve.PaperGridMass
import ECSolve.ScalarAuxiliary

noncomputable section
namespace ECSolve.ShortBox.Weighted
open ECIdentity Fourier Scalar Finset
variable {X I : Type} {m ℓ L D : ℕ} (s : Finset X) (c P : X → ℤ)

def phase (ζ : ℂ) (h : ℕ) := ∑ x ∈ s, (c x:ℂ) * (ζ ^ P x) ^ h

theorem inversion_sum {ζ : ℂ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (f : ℕ → ℤ) :
    average m (weight m ζ f) (phase s c P ζ) =
      ((∑ x ∈ s, c x * f (Fourier.residue m (P x)) : ℤ) : ℂ) := by
  rw [average,div_eq_iff (by positivity : (m:ℂ) ≠ 0)]
  simp only [phase,mul_sum,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc,← inversion hm hζ f (P x),mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem recover {ζ : ℂ} {f : ℕ → ℤ} {a b : ℕ → ℂ} (hm : 0 < m)
    (hζ : IsPrimitiveRoot ζ m) (hℓ : m ≤ ℓ) (hf : ∀ j < m, |f j| ≤ (ℓ:ℤ))
    (hs : ∑ x ∈ s, (c x).natAbs ≤ (2*L)^D)
    (ha : ∀ h < m, ‖a h - weight m ζ f h‖ ≤ tolerance ℓ L D)
    (hb : ∀ h < m, ‖b h - phase s c P ζ h‖ ≤ tolerance ℓ L D) :
    round (average m a b).re = ∑ x ∈ s, c x * f (Fourier.residue m (P x)) := by
  have hw (h : ℕ) (_ : h < m) := norm_weight hm hζ hℓ hf h
  have hp (h : ℕ) (_ : h < m) :
      ‖phase s c P ζ h‖ ≤ ((∑ x ∈ s, (c x).natAbs:ℕ):ℝ) := by
    rw [Nat.cast_sum]
    apply norm_sum_le_of_le
    intro x _
    rw [norm_mul,norm_pow,norm_zpow,hζ.norm'_eq_one hm.ne',one_zpow,one_pow,mul_one,
      Complex.norm_intCast]
    simp
  have he := (average_error hm hw hp ha hb).trans_lt (precision_bound hs ℓ)
  rw [inversion_sum s c P hm hζ] at he
  exact (unique_round he).2.1

variable [Fintype I] [Fact ℓ.Prime]

def logPhase (b : I → ZMod ℓ) (e : X → I → ℤ) (x : X) :=
  ∑ i, (Domain.logs b i:ℤ) * e x i

theorem decode (b : I → ZMod ℓ) (e : X → I → ℤ) (hb : ∀ i, b i ≠ 0)
    (hs : ∑ x ∈ s, (c x).natAbs ≤ (2*L)^D)
    (T : Responses) (r t : ℕ)
    (hl : ∀ h < ℓ-1, ‖T.left (generator ℓ) r h -
      weight (ℓ-1) (ExactNode.root ℓ) (representatives (generator ℓ)) h‖ ≤ tolerance ℓ L D)
    (hr : ∀ h < ℓ-1, ‖T.right t h -
      phase s c (logPhase b e) (ExactNode.root ℓ) h‖ ≤ tolerance ℓ L D) :
    T.decode (generator ℓ) r t = ∑ x ∈ s, (c x : ZMod ℓ) * ∏ i, b i ^ e x i := by
  classical
  have hm := Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt
  have hg := generator_spec (ℓ := ℓ)
  have hf (j : ℕ) (_ : j < ℓ-1) : |representatives (generator ℓ) j| ≤ (ℓ:ℤ) := by
    rw [representatives,abs_of_nonneg (by positivity)]
    exact_mod_cast (generator ℓ ^ j).val_lt.le
  rw [T.decode_eq (Fact.out : ℓ.Prime).one_lt,recover s c _ hm
    (ExactNode.root_primitive ℓ) (Nat.sub_le _ _) hf hs hl hr,Int.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Int.cast_mul,representatives,Int.cast_natCast,ZMod.natCast_zmod_val,
    pow_residue hm hg,logPhase]
  congr 1
  generalize (univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,zpow_add₀ (hg.ne_zero hm.ne'),zpow_mul,zpow_natCast,ih,
      Domain.logs,← (shortLog_spec (hb i)).2]
end ECSolve.ShortBox.Weighted
