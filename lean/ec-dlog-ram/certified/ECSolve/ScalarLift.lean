import ECSolve.ScalarAuxiliary
import ECIdentity.Reassembly

/-!
# Lifting an ordinary power sum to one integer polynomial

The polynomial serves as a proof witness only. Its auxiliary values
are computed directly from the input digits and phase responses.
-/

namespace ECSolve.Scalar

open Finset Polynomial ECIdentity Reassembly

variable {K σ β : Type*} [Field K] {d L H ℓ : ℕ}

def digitEval (E : Encoding K) (a : K) (x : ZMod ℓ) : ZMod ℓ :=
  ∑ j : Fin E.m, (E.digits a j : ZMod ℓ) * x^j.val

theorem digitEval_eq (E : Encoding K) (a : K) (x : ZMod ℓ) :
    digitEval E a x = eval₂RingHom (Int.castRingHom (ZMod ℓ)) x (E.poly a) := by
  rw [Encoding.poly, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coe_eval₂RingHom, eval₂_monomial]
  simp

def heightBits (E : Encoding K) (d H L : ℕ) : ℕ :=
  Nat.clog 2 L * d + Nat.clog 2 (1 + E.m * E.p) * H

def degree (E : Encoding K) (H : ℕ) : ℕ := H * E.m

theorem height_le (E : Encoding K) (d H L : ℕ) :
    L^d * (1 + E.m * E.p)^H ≤ 2^(heightBits E d H L) := by
  rw [heightBits, pow_add, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) L) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)

namespace Domain

variable (B : Domain σ d) [Fintype β] [Fintype σ] [DecidableEq σ]

noncomputable def liftSum (E : Encoding K) (b : β → K) (p : β → (σ → ℤ) → ℤ) : ℤ[X] :=
  Flatten.Node B.box (E.poly ∘ b) p

theorem lift_target (E : Encoding K) (b : β → K) (p : β → (σ → ℤ) → ℤ) :
    E.atRoot (B.liftSum E b p) = Flatten.Node B.box b p := by
  simp only [liftSum, Flatten.Node, map_sum, map_prod, map_pow, Function.comp_apply,
    Encoding.atRoot_poly]

theorem lift_degree (E : Encoding K) (b : β → K) {p : β → (σ → ℤ) → ℤ}
    (he : ∀ z ∈ B.box, ∑ i, (p i z).toNat ≤ H) :
    (B.liftSum E b p).natDegree ≤ degree E H := by
  unfold liftSum Flatten.Node degree
  refine natDegree_sum_le_of_forall_le _ _ fun z hz => ?_
  exact prod_degree _ (fun i => (p i z).toNat) (E.poly ∘ b)
    (fun i _ => (E.poly_degree _).trans (Nat.sub_le _ _)) (he z hz)

theorem lift_size (E : Encoding K) (b : β → K) {p : β → (σ → ℤ) → ℤ}
    (he : ∀ z ∈ B.box, ∑ i, (p i z).toNat ≤ H) (hw : ∀ i, B.len i ≤ L) :
    size (B.liftSum E b p) ≤ 2^(heightBits E d H L) := by
  unfold liftSum Flatten.Node
  apply (size_sum _ _).trans
  calc
    _ ≤ ∑ _z ∈ B.box, (1 + E.m * E.p)^H := by
      refine sum_le_sum fun z hz => ?_
      exact prod_growth (by omega) _ (fun i => (p i z).toNat) (E.poly ∘ b)
        (fun i _ => (E.poly_size _).trans (Nat.le_add_left _ _)) (he z hz)
    _ = B.box.card * (1 + E.m * E.p)^H := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := (Nat.mul_le_mul_right _ (B.card_le hw)).trans (height_le E d H L)

theorem lift_eval [Fact ℓ.Prime] {run : Solver} (hv : Valid run)
    (E : Encoding K) (b : β → K) {p : β → (σ → ℤ) → ℤ}
    (hp : ∀ i, B.Quadratic (p i)) (hn : ∀ z ∈ B.box, ∀ i, 0 < p i z)
    (hw : ∀ i, B.len i ≤ L) (x : ZMod ℓ) :
    B.primeNode run L (fun i => digitEval E (b i) x) p =
      ((B.liftSum E b p).map (Int.castRingHom (ZMod ℓ))).eval x := by
  rw [B.primeNode_correct hv _ hp hn hw, eval_map, ← coe_eval₂RingHom]
  simp only [liftSum, Flatten.Node, map_sum, map_prod, map_pow, digitEval_eq, Function.comp_apply]

end Domain
end ECSolve.Scalar
