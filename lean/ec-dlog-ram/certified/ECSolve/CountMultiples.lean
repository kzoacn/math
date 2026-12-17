import ECSolve.CountStep

/-!
# A recurrence for scalar multiplication on the Kummer line

The recurrence is over the given field. The proof over an algebraically
closed field treats every affine point, including exceptional points of the
individual chord formulas.
-/

noncomputable section
namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K L : Type*} [Field K] [Field L] (W : Affine K)

namespace Coord

def pair : ℕ → Coord K × Coord K
  | 0 => (origin,input)
  | n+1 =>
    let t := pair n
    (t.2,step W t.2 input t.1)

def multiple (n : ℕ) : Coord K := (pair W n).1

@[simp] lemma multiple_zero : multiple W 0 = origin := rfl

@[simp] lemma multiple_one : multiple W 1 = input := rfl

lemma pair_eq (n : ℕ) : pair W n = (multiple W n, multiple W (n+1)) := rfl

lemma multiple_step (n : ℕ) :
    multiple W (n+2) = step W (multiple W (n+1)) input (multiple W n) := rfl

def map (f : K →+* L) (A : Coord K) : Coord L := ⟨A.num.map f, A.den.map f⟩

@[simp] lemma map_origin (f : K →+* L) : map f origin = origin := by
  simp [map,origin]

@[simp] lemma map_input (f : K →+* L) : map f input = input := by
  simp [map,input]

lemma map_step (f : K →+* L) (A B D : Coord K) :
    map f (step W A B D) = step (W.map f) (map f A) (map f B) (map f D) := by
  simp [map,step,prod,middle,k₁₁,k₁₂,Polynomial.map_div]

lemma map_multiple (f : K →+* L) (n : ℕ) :
    map f (multiple W n) = multiple (W.map f) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih jh => rw [multiple_step,map_step,ih,jh,map_input,multiple_step]

variable [DecidableEq K]

/-- Full pointwise correctness and the exact degree of the numerator. -/
structure Multiplies (A : Coord K) (n : ℕ) : Prop where
  good : A.Good
  size : A.num.natDegree = n^2
  all : ∀ {x y} (h : W.Nonsingular x y), A.At x (n • Point.some x y h)

variable {W}

lemma Multiplies.models {A : Coord K} {n : ℕ} (h : Multiplies W A n) :
    A.Models (n • AddMonoidHom.id W.Point) :=
  models_of_affine (fun hp => h.all hp)

lemma multiple_ok [IsAlgClosed K] (hΔ : W.Δ ≠ 0) (n : ℕ) :
    Multiplies W (multiple W n) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨good_origin,by simp [origin],?_⟩
    intro x y h
    rw [zero_smul]
    exact origin_at x
  | one =>
    refine ⟨good_input,by simp [input],?_⟩
    intro x y h
    rw [one_smul]
    exact input_at h
  | more n ih jh =>
    have hi : input.Models (AddMonoidHom.id W.Point) := models_of_affine (fun h => input_at h)
    have hd : (multiple W n).Models ((n+1) • AddMonoidHom.id W.Point - AddMonoidHom.id W.Point) := by
      rw [add_nsmul,one_smul,add_sub_cancel_right]
      exact ih.models
    have hs := step_models hΔ jh.models hi hd ih.good
    rw [multiple_step]
    refine ⟨hs.good hΔ jh.good good_input ih.good,?_,?_⟩
    · have he := hs.size jh.good good_input ih.good
      rw [ih.size,jh.size,input,natDegree_X] at he
      apply Nat.add_left_cancel (n := n^2)
      rw [input,he]
      ring
    intro x y h
    rw [show n+2 = n+1+1 from rfl,add_nsmul _ (n+1) 1,one_smul]
    apply hs.at_sum (jh.all h) (input_at h)
    rw [add_nsmul,one_smul,add_sub_cancel_right]
    exact ih.all h

end Coord

/-- Denominator of the scalar-multiplication map. -/
def torsion (n : ℕ) := (Coord.multiple W n).den

lemma map_torsion (f : K →+* L) (n : ℕ) :
    (torsion W n).map f = torsion (W.map f) n :=
  congrArg Coord.den (Coord.map_multiple W f n)

end ECSolve.Count
