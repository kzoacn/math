import ECSolve.PaperWindowLattice

namespace ECSolve.ShortBox.Window
open Finset ECIdentity.Joint
variable {m n : ℕ} {Y σ : Type*} {L : Y → σ → ℤ}

theorem square {f : Y → Vec m} (hf : ∀ i, Poly L 1 (fun y => f y i))
    (S : Finset (Fin m)) :
    Poly L 2 (fun y => ((∑ i ∈ S, (f y i)^2).toNat:ℤ)) := by
  have h (y : Y) : 0 ≤ ∑ i ∈ S, (f y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have eq (y : Y) : ((∑ i ∈ S, (f y i)^2).toNat:ℤ) = ∑ i : S, (f y i.val)*(f y i.val) := by
    rw [Int.toNat_of_nonneg (h y),← sum_attach]; simp only [sq]; rfl
  simp_rw [eq]
  exact Poly.sum fun i => (hf i.val).mul (hf i.val)

theorem args_poly (t : Tree m n) (e : ℕ) (f : Y → Vec m) (z : Y → Trail m n)
    (hf : ∀ i, Poly L 1 (fun y => f y i))
    (ha : ∀ j i, Poly L 1 (fun y => (z y j).1 i))
    (hb : ∀ j i, Poly L 1 (fun y => (z y j).2 i)) (i : Fin (count n)) :
    Poly L 2 (fun y => (arguments t e (f y) (z y) i : ℤ)) := by
  induction t generalizing e f with
  | point p =>
    exact square (f:=fun y i => f y i-p i) (fun i => (hf i).sub (Poly.const _)) univ
  | @step n I J t ih =>
    change Fin (count n + 2) at i
    cases i using Fin.cases
    · simp only [arguments]
      exact square hf I
    · rename_i i
      cases i using Fin.cases
      · let u := fun y => residual (radix e) (f y) (z y 0)
        have hn (y) : 0 ≤ normSq (u y) := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
        change Poly L 2 (fun y => ((normSq (u y)).toNat:ℤ))
        simp_rw [Int.toNat_of_nonneg (hn _),normSq,sq]
        apply Poly.sum
        intro j
        have h : Poly L 1 (fun y => (u y).1 j) :=
          ((hf j).sub ((ha 0 j).const_mul _)).sub ((hb 0 j).const_mul _)
        exact (h.mul h).add ((hb 0 j).mul (hb 0 j))
      · rename_i i
        apply ih (advance e) (fun y => next I J (f y) (z y 0))
          (fun y j => z y j.succ) _ (fun j => ha j.succ) (fun j => hb j.succ) i
        intro j
        simp only [next,ECIdentity.ShortWindow.select]
        split
        · exact hf j
        · exact ha 0 j

def pack (p : Variables m n) := Lifted.Grid.flat (p.2,p.1)

theorem quadratic (t : Tree m n) (e : ℕ) (a b : Vec m) (S : Finset (Fin m))
    (i : Fin (count n + 1)) :
    Poly pack 2 (fun p => (indices t e (start a b S) p i : ℤ)) := by
  have hv (j : Fin m) : Poly pack 1 (fun p : Variables m n => p.1 j) := Poly.coord (L:=pack (m:=m) (n:=n)) (.inr j)
  cases i using Fin.cases
  · simp only [indices,Fin.cons_zero]
    exact square hv univ
  · rename_i i
    simp only [indices,Fin.cons_succ]
    refine args_poly t e (fun p : Variables m n => start a b S p.1) Prod.snd ?_
      (fun j l => Poly.coord (L:=pack (m:=m) (n:=n)) (.inl (j,false,l))) (fun j l => Poly.coord (L:=pack (m:=m) (n:=n)) (.inl (j,true,l))) i
    intro j
    simp only [start,ECIdentity.ShortWindow.select]
    split <;> exact (hv j).sub (Poly.const _)
end ECSolve.ShortBox.Window
