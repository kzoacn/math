import ECSolve.ProjectPoly
import ECIdentity.Flatten

/-!
# Specialization using finite coefficient tables

At height d only the first d + 1 coefficients matter. The weights may
also be formed in the quotient ring. All their denominators are units
on the initial fibre, even in characteristic two.
-/

noncomputable section
namespace ECSolve.Project
open Finset PowerSeries
open ECIdentity.Uniqueness (cut)
open ECIdentity.Flatten (Jet rep rep_unique)

variable {ι K : Type*} [Field K] {y₀ : ι → K} {Y : ι → Bool → K⟦X⟧}
  {L N : ι → Polynomial K} {k d : ℕ} {f : Ring ι K}

/-- Both branch weights use the same inverse. -/
def jetBasis (k : ℕ) (a : K) (U : Bool → Jet K k) (I : Jet K k) (b : Bool) : Jet K k :=
  (if b then cut K k (C a) - U false else U true - cut K k (C a)) * I

theorem Valid.jetBasis_eq (h : Valid y₀ Y L N) (i : ι)
    {U : Bool → Jet K k} {I : Jet K k}
    (hU : ∀ b, U b = cut K k (Y i b)) (hI : (U true - U false) * I = 1) (b : Bool) :
    jetBasis k (y₀ i) U I b = cut K k (basis y₀ Y i b) := by
  have hi : I = cut K k (Y i true - Y i false)⁻¹ := by
    apply ((h.unit i).map (cut K k)).mul_left_cancel
    rw [← map_mul, h.cancel, map_one, map_sub, ← hU, ← hU, hI]
  cases b <;> simp [jetBasis, basis, hU, hi]

variable [Fintype ι]

def jetWeight (k : ℕ) (y₀ : ι → K) (U : ι → Bool → Jet K k) (I : ι → Jet K k)
    (ε : ι → Bool) : Jet K k :=
  ∏ i, jetBasis k (y₀ i) (U i) (I i) (ε i)

theorem Valid.jetWeight_eq (h : Valid y₀ Y L N)
    {U : ι → Bool → Jet K k} {I : ι → Jet K k}
    (hU : ∀ i b, U i b = cut K k (Y i b)) (hI : ∀ i, (U i true - U i false) * I i = 1)
    (ε : ι → Bool) : jetWeight k y₀ U I ε = cut K k (weight y₀ Y ε) := by
  rw [weight,map_prod]
  exact prod_congr rfl fun i _ => h.jetBasis_eq i (hU i) (hI i) (ε i)

namespace Valid
variable [DecidableEq ι] (h : Valid y₀ Y L N) (hf : Height.Poly (vars y₀ Y) d f) (hd : d ≤ k)
include h hf hd

theorem recover_trunc :
    (trunc (k+1) (∑ ε, weight y₀ Y ε * f.2 ε)).eval 1 = f.1 := by
  obtain ⟨p,hp,he,hv⟩ := h.project hf
  rw [he, trunc_coe_eq_self (Nat.lt_succ_of_le (hp.trans hd)), hv]

theorem recover_coeff :
    (∑ n ∈ range (k+1), coeff n (∑ ε, weight y₀ Y ε * f.2 ε)) = f.1 := by
  obtain ⟨p,hp,he,hv⟩ := h.project hf
  rw [he, ← hv, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp.trans hd))]
  simp only [Polynomial.coeff_coe,one_pow,mul_one]

theorem recover_sum {r : Jet K k}
    (hr : r = cut K k (∑ ε, weight y₀ Y ε * f.2 ε)) : (rep r).eval 1 = f.1 := by
  obtain ⟨p,hp,he,hv⟩ := h.project hf
  rw [he] at hr
  rw [rep_unique r p (hp.trans hd) hr.symm,hv]

theorem recover {w u : (ι → Bool) → Jet K k}
    (hw : ∀ ε, w ε = cut K k (weight y₀ Y ε)) (hu : ∀ ε, u ε = cut K k (f.2 ε)) :
    (rep (∑ ε, w ε * u ε)).eval 1 = f.1 := by
  apply h.recover_sum hf hd
  simp only [hw,hu,map_sum,map_mul]

theorem recover_branches {U : ι → Bool → Jet K k} {I : ι → Jet K k}
    {u : (ι → Bool) → Jet K k}
    (hU : ∀ i b, U i b = cut K k (Y i b)) (hI : ∀ i, (U i true - U i false) * I i = 1)
    (hu : ∀ ε, u ε = cut K k (f.2 ε)) :
    (rep (∑ ε, jetWeight k y₀ U I ε * u ε)).eval 1 = f.1 :=
  h.recover hf hd (h.jetWeight_eq hU hI) hu

end Valid
end ECSolve.Project
