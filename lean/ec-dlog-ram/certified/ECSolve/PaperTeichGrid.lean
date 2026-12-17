import ECSolve.PaperTeichField
import ECSolve.PaperQuotientSplitFree

namespace ECSolve.ShortBox.Teich
open Primary Lifted Grid Polynomial Finset
noncomputable section
variable (B : Presentation) {A V m g : ℕ}

def height (D : ℕ) := B.degree * D.factorization B.p

abbrev RingAt (D : ℕ) := Tower (AdjoinRoot (modulus B)) B.p (height B D)

def proj (D : ℕ) : ℤ[X] →+* RingAt B D :=
  (Ideal.Quotient.mk (ideal _ B.p (height B D))).comp (AdjoinRoot.mk (modulus B))

def lift (D : ℕ) : B.K →*₀ RingAt B D :=
  (model B).sectionMap B.prime_p.ne_zero (height B D)

theorem grid (l : Level A m) (d : Fin m → ℕ) (hd : ∀ i, d i ≤ g)
    (S : Finset (Vec m)) (c : Vec m → ℤ) (f : Vec m → B.K)
    (hs : ∀ x, c x ≠ 0 → f x ≠ 0 → x ∈ S)
    (hc : ∀ x, c x ≠ 0 → f x ≠ 0 → Covers A V d x)
    (P : Point m g → ℤ[X])
    (hP : ∀ u ∈ Free.space A V g d, c (output A d u) ≠ 0 →
      proj B (Free.mass l g d) (P u) = lift B (Free.mass l g d) (f (output A d u))) :
    recover B (Free.mass l g d) (∑ u ∈ Free.space A V g d, C (Grid.coeff l u * c (output A d u)) * P u) =
      ∑ x ∈ S, (c x:B.K)*f x := by
  let D := Free.mass l g d
  let n := height B D
  let Y := fun x => (c x:AdjoinRoot (modulus B)) * ((model B).lift (f x))^B.p^n
  let F := fun x => (c x:RingAt B D)*lift B D (f x)
  have hF (x) (h : F x ≠ 0) : c x ≠ 0 ∧ f x ≠ 0 :=
    ⟨fun hh => h (by simp [F,hh]),fun hh => h (by simp [F,hh])⟩
  have ha := Free.assemble (V := V) l d hd S F
    (fun x hx => hs x (hF x hx).1 (hF x hx).2)
    (fun x hx => hc x (hF x hx).1 (hF x hx).2)
  rw [Free.flatten] at ha
  trans red B (∑ x ∈ S, Y x)
  · apply recover_ok B (Free.mass_pos l d) (n := n) (Nat.le_mul_of_pos_left _ B.degree_pos)
    change proj B D _ = (D:RingAt B D) * _
    rw [map_sum]
    trans ∑ u ∈ Free.space A V g d, (Grid.coeff l u:RingAt B D) * F (output A d u)
    · refine sum_congr rfl fun u hu => ?_
      rw [map_mul,show ∀ z : ℤ, proj B D (C z) = (z:RingAt B D) from
        fun z => DFunLike.congr_fun (RingHom.ext_int ((proj B D).comp C) (Int.castRingHom _)) z,Int.cast_mul,mul_assoc]
      by_cases hh : c (output A d u) = 0
      · simp [F,hh]
      rw [hP u hu hh]
    · rw [ha,map_sum]
      unfold D
      congr 1
  · rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold Y
    rw [show red B = (model B).reduce by rfl,map_mul,map_intCast]
    exact congrArg ((c x : B.K) * ·) (
      (model B).reduction (d := B.degree) B.card (D.factorization B.p) (f x))
end
end ECSolve.ShortBox.Teich
