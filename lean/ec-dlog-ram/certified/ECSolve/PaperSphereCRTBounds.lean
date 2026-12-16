import ECSolve.PaperSphereCRTRate
namespace ECSolve.FineDigits.SphereCRT
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {A g m Y d a : ℕ}

theorem scan_mono {d u v : ℕ} (h : u ≤ v) : Scalar.scanLimit d u ≤ Scalar.scanLimit d v := by
  unfold Scalar.scanLimit PrimeSupply.limit
  have hh := Nat.clog_mono_right 2 (Nat.add_le_add_left (Nat.add_le_add_right h 4) (d+1+1))
  gcongr

theorem log_le {ι : Type*} {ℓ : ℕ} (b : ι → ZMod ℓ) (i : ι) :
    Scalar.Domain.logs b i ≤ ℓ := by
  unfold Scalar.Domain.logs Scalar.shortLog Scalar.firstHit
  cases he : (List.range (ℓ-1)).find? _ with
  | none => simp
  | some x => exact (List.mem_range.mp (List.mem_of_find?_eq_some he)).le.trans (Nat.sub_le ..)

variable (B : Presentation) (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (A R a D : ℕ)

def crtBits := Nat.clog 2 (SphereOuter.size B w j r L (allLevel A m) R a D)
def primes := Scalar.primes (auxDegree B (Sphere.alphabet R a) a A m D g) (crtBits B w j r L A R a D)

local notation "N₁" => Free.mass (allLevel A m) (2*g) (levels L r)
local notation "E" => exponentLimit (Sphere.alphabet R a) a A m D g
local notation "T₁" => primes B w j r L A R a D
local notation "d₁" => auxDegree B (Sphere.alphabet R a) a A m D g

structure Fits (H : ℕ) : Prop where
  liftHeight : height B N₁ ≤ H
  liftPrecision : Nat.clog 2 (precision B N₁) ≤ H
  slots : RAM.dimCount a (axes a m (2*g)) ≤ H
  exponent : E ≤ H
  degree : d₁ ≤ H
  precisionBits : crtBits B w j r L A R a D ≤ H
  scan : Scalar.scanLimit d₁ (crtBits B w j r L A R a D) ≤ H
  count : (T₁).card ≤ H
  samples : ∑ ℓ ∈ T₁, ℓ ≤ H
  phases : ∑ ℓ ∈ T₁, ℓ*(ℓ-1) ≤ H
  prime : ∀ ℓ ∈ T₁, ℓ ≤ H
  log : ∀ ℓ ∈ T₁, ∀ (b : SlotsFor a m g → ZMod ℓ) i, Scalar.Domain.logs b i ≤ H

theorem fits_of_cap {H : ℕ}
    (hc : cap (Sphere.alphabet R a) a A m D g B.degree B.p.log2 ≤ H) :
    Fits B w j r L A R a D H := by
  let Z := Scalar.scanLimit d₁ (crtBits B w j r L A R a D)
  have hb := size_bits B w j r L A R a D
  have hz : (Z+1)^3 ≤ H := by
    apply le_trans _ hc
    exact le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (scan_mono hb) 1) 3)
      (Nat.le_add_left ..)
  have hz' := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hz
  have ht : (T₁).card ≤ Z+1 := Scalar.primes_upper _ _
  have hp : ∀ ℓ ∈ T₁, ℓ ≤ Z := fun _ h => (Scalar.primes_spec h).2.2
  have hs : ∀ f : ℕ → ℕ, (∀ ℓ ∈ T₁, f ℓ ≤ (Z+1)^2) → ∑ ℓ ∈ T₁, f ℓ ≤ H := by
    intro f hf
    refine (sum_le_sum hf).trans ?_
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ ht).trans (by rw [pow_succ'] at hz; exact hz)
  unfold cap at hc
  dsimp only at hc
  refine ⟨(height_bound B A _).trans (by omega),
    (Nat.clog_le_of_le_pow (prec_bits B A _)).trans (by omega), by omega, by omega,
    by unfold auxDegree; omega, hb.trans (by omega), (Nat.le_succ _).trans hz', ht.trans hz',
    hs _ (fun ℓ h => ((hp ℓ h).trans (Nat.le_succ _)).trans (Nat.le_self_pow (by decide) _)),
    hs _ ?_, fun ℓ h => ((hp ℓ h).trans (Nat.le_succ _)).trans hz',
    fun ℓ h b i => (log_le b i).trans (((hp ℓ h).trans (Nat.le_succ _)).trans hz')⟩
  intro ℓ h
  have hℓ := hp ℓ h
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

end ECSolve.FineDigits.SphereCRT
