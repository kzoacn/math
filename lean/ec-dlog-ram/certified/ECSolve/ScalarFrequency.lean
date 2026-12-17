import ECSolve.ScalarInterpolate
import ECIdentity.ExactNode

/-!
# A common interface for the positive and negative characters

All frequency coefficients are reduced independently. A negative
character is a phase on the one-point box of dimension zero.
-/

namespace ECSolve.Scalar

open Finset ECIdentity

variable {σ : Type*} {d ℓ : ℕ}

theorem periodic {m : ℕ} (hm : 0 < m) {a b : ℤ} (h : (a : ZMod m) = b) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a / m) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * b / m) := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a m).mp h.symm
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [sub_eq_iff_eq_add.mp hu, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Complex.exp_eq_exp_iff_exists_int]
  exact ⟨u, by field_simp; ring⟩

namespace Phase

def reduce (P : Phase d) (h : ℕ) : Phase d :=
  { P with
    Q := fun i j => ((h : ℤ) * P.Q i j) % (P.m : ℤ)
    L := fun i => ((h : ℤ) * P.L i) % (P.m : ℤ)
    c := ((h : ℤ) * P.c) % (P.m : ℤ) }

def Reduced (P : Phase d) : Prop :=
  (∀ i j, 0 ≤ P.Q i j ∧ P.Q i j < P.m) ∧
    (∀ i, 0 ≤ P.L i ∧ P.L i < P.m) ∧ 0 ≤ P.c ∧ P.c < P.m

theorem reduced (P : Phase d) (hm : 0 < P.m) (h : ℕ) : (P.reduce h).Reduced := by
  have h₁ : 0 < (P.m : ℤ) := by omega
  have hh (a : ℤ) : 0 ≤ a % (P.m : ℤ) ∧ a % (P.m : ℤ) < P.m :=
    ⟨Int.emod_nonneg _ h₁.ne', Int.emod_lt_of_pos _ h₁⟩
  exact ⟨fun _ _ => hh _, fun _ => hh _, hh _⟩

theorem reduce_eval (P : Phase d) (h : ℕ) (x : Fin d → ℤ) :
    ((P.reduce h).eval x : ZMod P.m) = ((h : ℤ) * P.eval x : ℤ) := by
  simp only [reduce, eval, Int.cast_mul, Int.cast_add, Int.cast_sum, ZMod.intCast_mod,
    mul_add, mul_sum, mul_assoc]

theorem reduce_total (P : Phase d) (hm : 0 < P.m) (h : ℕ) :
    (P.reduce h).total = ∑ x ∈ P.box,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℤ) * P.eval x : ℤ) / P.m) :=
  sum_congr rfl fun x _ => periodic hm (P.reduce_eval h x)

end Phase

/-- The negative character used for the inverse transform. -/
def negative (ℓ h j : ℕ) : Phase 0 :=
  ⟨0, 0, ℓ-1, 0, 0, (-(h : ℤ) * j) % ((ℓ-1 : ℕ) : ℤ)⟩

theorem negative_reduced (hℓ : 1 < ℓ) (h j : ℕ) : (negative ℓ h j).Reduced := by
  have hm : (0 : ℤ) < ((ℓ - 1 : ℕ) : ℤ) := by omega
  exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩

theorem negative_total (hℓ : 1 < ℓ) (h j : ℕ) :
    (negative ℓ h j).total = ((ExactNode.root ℓ ^ j)⁻¹) ^ h := by
  have hb : (negative ℓ h j).box = {0} := by
    ext x
    refine iff_of_true ?_ (mem_singleton.mpr (Subsingleton.elim _ _))
    exact Fintype.mem_piFinset.mpr fun i => Fin.elim0 i
  rw [Phase.total, hb, sum_singleton]
  have he : (negative ℓ h j).eval 0 = (-(h : ℤ) * j) % ((ℓ-1 : ℕ) : ℤ) := by
    simp [Phase.eval, negative]
  rw [he]
  refine (periodic (Nat.sub_pos_of_lt hℓ) (ZMod.intCast_mod (-(h : ℤ) * j) _)).trans ?_
  rw [← ExactNode.negative_eq, ExactNode.character, ExactNode.negative]
  push_cast
  congr 1
  ring

namespace Domain

variable (B : Domain σ d)

/-- The modulus doubles to absorb integer-valued quadratics with
half-integral coefficients. -/
def positive (f : (σ → ℤ) → ℤ) (ℓ h : ℕ) : Phase d :=
  (B.doubled f (2 * (ℓ-1))).reduce h

theorem positive_reduced (f : (σ → ℤ) → ℤ) (hℓ : 1 < ℓ) (h : ℕ) :
    (B.positive f ℓ h).Reduced :=
  Phase.reduced _ (show 0 < 2*(ℓ-1) by omega) _

variable [Fintype σ] [DecidableEq σ]

theorem positive_total {f : (σ → ℤ) → ℤ} (hf : B.Quadratic f) (hℓ : 1 < ℓ) (h : ℕ) :
    (B.positive f ℓ h).total = Fourier.phase (ExactNode.root ℓ) B.box f h := by
  rw [positive, Phase.reduce_total _ (show 0 < 2*(ℓ-1) by omega), doubled_box,
    Fourier.phase, ← B.sum_cube]
  refine sum_congr rfl fun x hx => ?_
  rw [doubled_eval B hf (B.mem_cube.mp hx), ExactNode.root,
    ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
  change Complex.exp (_ / ((2 * (ℓ-1) : ℕ) : ℂ)) = _
  push_cast
  congr 1
  ring

end Domain
end ECSolve.Scalar
