import ECSolve.ScalarLift

/-!
# Extracting coefficients by a full scan of nonzero residues

The required samples are precisely the integers from 1 through
ℓ − 1. A zero of any lifted base is allowed among these nodes.
-/

namespace ECSolve.Scalar

open Finset Polynomial ECIdentity Reassembly

variable {K σ β : Type*} [Field K] {d L H ℓ : ℕ}

section Prime

variable [Fact ℓ.Prime]

private theorem node_nonzero {j : ℕ} (hj : j < ℓ-1) : ((j+1 : ℕ) : ZMod ℓ) ≠ 0 := by
  rw [← ZMod.val_ne_zero, ZMod.val_natCast_of_lt (by omega : j+1 < ℓ)]
  omega

theorem sum_units (F : ZMod ℓ → ZMod ℓ) :
    (∑ x : (ZMod ℓ)ˣ, F (x : ZMod ℓ)) = ∑ j ∈ range (ℓ-1), F (↑(j+1 : ℕ)) := by
  have hx (x : (ZMod ℓ)ˣ) : 0 < (x : ZMod ℓ).val :=
    Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr x.ne_zero)
  refine sum_bij' (fun x _ => (x : ZMod ℓ).val - 1)
    (fun j hj => Units.mk0 ((j+1 : ℕ) : ZMod ℓ) (node_nonzero (mem_range.mp hj)))
    ?_ (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro x _
    have := (x : ZMod ℓ).val_lt
    have := hx x
    simp only [mem_range]
    omega
  · intro x _
    apply Units.ext
    rw [Units.val_mk0, Nat.sub_add_cancel (hx x), ZMod.natCast_zmod_val]
  · intro j hj
    have := mem_range.mp hj
    simp only [Units.val_mk0, ZMod.val_natCast_of_lt (by omega : j+1 < ℓ)]
    omega
  · intro x _
    rw [Nat.sub_add_cancel (hx x), ZMod.natCast_zmod_val]

theorem extract {i : ℕ} (q : (ZMod ℓ)[X]) (hq : q.natDegree < ℓ-1) (hi : i < ℓ-1) :
    q.coeff i = -∑ j ∈ range (ℓ-1),
      ((j+1 : ℕ) : ZMod ℓ)^(ℓ-1-i) * q.eval (↑(j+1 : ℕ)) := by
  rw [Fourier.selector q (by rw [ZMod.card]; exact hq) (by rw [ZMod.card]; exact hi),
    Fourier.cast_period, div_neg, div_one,
    sum_units (fun x => (x^i)⁻¹ * q.eval x)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [pow_sub_of_lt _ hi, ZMod.pow_card_sub_one_eq_one (node_nonzero (mem_range.mp hj)), one_mul]

end Prime

namespace Domain

variable (B : Domain σ d) [Fintype β]

def residue (run : Solver) (E : Encoding K) (L : ℕ) (b : β → K)
    (p : β → (σ → ℤ) → ℤ) (i ℓ : ℕ) : ZMod ℓ :=
  -∑ j ∈ range (ℓ-1),
    let x := ((j+1 : ℕ) : ZMod ℓ)
    x^(ℓ-1-i) * B.primeNode run L (fun k => digitEval E (b k) x) p

variable [Fintype σ] [DecidableEq σ]

theorem residue_correct [Fact ℓ.Prime] {run : Solver} (hv : Valid run)
    (E : Encoding K) (b : β → K) {p : β → (σ → ℤ) → ℤ}
    (hp : ∀ i, B.Quadratic (p i)) (hn : ∀ z ∈ B.box, ∀ i, 0 < p i z)
    (he : ∀ z ∈ B.box, ∑ i, (p i z).toNat ≤ H) (hw : ∀ i, B.len i ≤ L)
    (hl : degree E H < ℓ-1) {i : ℕ} (hi : i ≤ degree E H) :
    B.residue run E L b p i ℓ = ((B.liftSum E b p).coeff i : ZMod ℓ) := by
  let q := (B.liftSum E b p).map (Int.castRingHom (ZMod ℓ))
  have hq : q.natDegree < ℓ-1 := natDegree_map_le.trans_lt ((B.lift_degree E b he).trans_lt hl)
  change _ = (Int.castRingHom (ZMod ℓ)) _
  rw [← coeff_map, extract q hq (hi.trans_lt hl), residue]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact congrArg (_ * ·) (B.lift_eval hv E b hp hn hw _)

end Domain
end ECSolve.Scalar
