import ECSolve.PaperWindowModes

namespace ECSolve.ShortBox.Window
open Gaussian.Gram.RatForm Finset Lifted
variable {l m n : ℕ}

abbrev Row (l m : ℕ) := Fin m → Aff l
abbrev Path (l m n : ℕ) := Fin n → Row l m × Row l m

def pad (I : Finset (Fin m)) (x : Row l m) : Row l (m+m) :=
  Fin.append (fun i => if i ∈ I then x i else Aff.const 0) (fun _ => Aff.const 0)

def remRow (A : ℕ) (x : Row l m) (z : Row l m × Row l m) : Row l (m+m) :=
  Fin.append (fun i => ((x i).add ((z.1 i).scale (-((A:ℚ)^2+1)))).add
    ((z.2 i).scale (-A))) z.2

def rows : {n : ℕ} → Tree m n → ℕ → Row l m → Path l m n → Fin (count n) → Row l (m+m)
  | _,.point p,_,x,_ => fun _ => pad univ (fun i => (x i).add (Aff.const (-p i)))
  | _,.step I J t,e,x,z => Fin.cons (pad I x) (Fin.cons (remRow (radix e) x (z 0))
      (rows t (advance e) (fun i => if i ∈ I \ J then x i else (z 0).1 i)
        (fun j => z j.succ)))

variable (v : BinaryEC.Duplication.Vec l)

noncomputable def normRow (x : Row l m) := ∑ i, ((x i).eval v)^2

theorem pad_eq (I : Finset (Fin m)) (x : Row l m) (a : Vec m)
    (hx : ∀ i, (x i).eval v = a i) :
    normRow v (pad I x) = ((∑ i ∈ I, (a i)^2).toNat:ℝ) := by
  have hn : 0 ≤ ∑ i ∈ I, (a i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [normRow,Fin.sum_univ_add,← Int.cast_natCast,Int.toNat_of_nonneg hn]
  simp only [pad,Fin.append_left,Fin.append_right]
  simp [apply_ite (fun t : Aff l => (t.eval v)^2),hx]

theorem rem_eq (A : ℕ) (x : Row l m) (z : Row l m × Row l m) (a : Vec m) (b : Pair m)
    (hx : ∀ i, (x i).eval v = a i) (ha : ∀ i, (z.1 i).eval v = b.1 i)
    (hb : ∀ i, (z.2 i).eval v = b.2 i) :
    normRow v (remRow A x z) = ((normSq (residual A a b)).toNat:ℝ) := by
  have hn : 0 ≤ normSq (residual A a b) :=
    sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [normRow,Fin.sum_univ_add,← Int.cast_natCast,Int.toNat_of_nonneg hn,← sum_add_distrib]
  simp only [normSq,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  simp only [remRow,Fin.append_left,Fin.append_right]
  simp [residual,hx,ha,hb]
  ring

theorem rows_eq (t : Tree m n) (e : ℕ) (x : Row l m) (z : Path l m n)
    (a : Vec m) (b : Trail m n) (hx : ∀ i, (x i).eval v = a i)
    (ha : ∀ j i, ((z j).1 i).eval v = (b j).1 i)
    (hb : ∀ j i, ((z j).2 i).eval v = (b j).2 i) (i : Fin (count n)) :
    normRow v (rows t e x z i) = (arguments t e a b i:ℝ) := by
  induction t generalizing e x a with
  | point p =>
    simp only [rows,arguments]
    apply pad_eq v univ _ (fun j => a j-p j)
    intro j
    simp [hx,sub_eq_add_neg]
  | @step n I J t ih =>
    change Fin (count n+2) at i
    cases i using Fin.cases
    · simp only [rows,arguments]
      exact pad_eq v I x a hx
    · rename_i i
      cases i using Fin.cases
      · simp only [rows,arguments]
        exact rem_eq v _ x _ a _ hx (ha 0) (hb 0)
      · simp only [rows,arguments]
        apply ih _ _ _ _ _ _ (fun j => ha j.succ) (fun j => hb j.succ)
        intro j
        unfold next ECIdentity.ShortWindow.select
        split
        · exact hx j
        · exact ha 0 j

end ECSolve.ShortBox.Window
