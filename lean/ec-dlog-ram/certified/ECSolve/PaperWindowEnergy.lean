import ECSolve.PaperWindowLattice
import ECSolve.PaperGridMass

namespace ECSolve.ShortBox.Window
open Lifted Finset Damping
variable {m n : ℕ}

def residuals : {n : ℕ} → Tree m n → ℕ → Vec m → Trail m n → Trail m n
  | _,.point _,_,_,_ => 0
  | _,.step I J t,e,x,z => Fin.cons (residual (radix e) x (z 0))
      (residuals t (advance e) (next I J x (z 0)) (fun i => z i.succ))

theorem residual_inj (A : ℕ) (x : Vec m) : Function.Injective (residual A x) := by
  intro u v h
  have h₂ := congrArg Prod.snd h
  change u.2 = v.2 at h₂
  refine Prod.ext (funext fun i => ?_) h₂
  have h₁ := congrFun (congrArg Prod.fst h) i
  simp only [residual,h₂,sub_left_inj,sub_right_inj] at h₁
  exact mul_left_cancel₀ (by positivity : (A:ℤ)^2+1 ≠ 0) h₁

theorem residuals_inj (t : Tree m n) (e : ℕ) (x : Vec m) :
    Function.Injective (residuals t e x) := by
  induction t generalizing e x with
  | point => intro u v _; exact Subsingleton.elim _ _
  | @step n I J t ih =>
    intro u v h
    have h₀ : u 0 = v 0 := residual_inj (radix e) x (by simpa [residuals] using congrFun h 0)
    have hh : (fun j : Fin n => u j.succ) = fun j => v j.succ := by
      apply ih (advance e) (next I J x (v 0))
      exact funext fun j => by simpa only [residuals,Fin.cons_succ,h₀] using congrFun h j.succ
    exact funext fun i => Fin.cases h₀ (fun j => congrFun hh j) i

def encode (t : Tree m n) (e : ℕ) (y : Vec m → Vec m) (p : Variables m n) : Grid.Point m n :=
  (residuals t e (y p.1) p.2,p.1)

theorem encode_inj (t : Tree m n) (e : ℕ) (y : Vec m → Vec m) :
    Function.Injective (encode t e y) := by
  rintro ⟨x,z⟩ ⟨x',z'⟩ h
  have h₁ : x = x' := congrArg Prod.snd h
  subst x'
  exact Prod.ext rfl (residuals_inj t e (y x) (congrArg Prod.fst h))

theorem trace_lower (t : Tree m n) (e : ℕ) (x : Vec m) (z : Trail m n) :
    ∑ j, (normSq (residuals t e x z j)).toNat ≤ ∑ i, arguments t e x z i := by
  induction t generalizing e x with
  | point => simp
  | @step n I J t ih =>
    rw [Fin.sum_univ_succ]
    erw [Fin.sum_univ_succ (n := count n+1),Fin.sum_univ_succ (n := count n)]
    simp only [residuals,arguments,Fin.cons_zero,Fin.cons_succ]
    exact (Nat.add_le_add_left (ih _ _ _) _).trans (Nat.le_add_left _ _)

def widthSum (t : Tree m n) (e w : ℕ) := ∑ i, (axes t e w i).width

theorem positive (t : Tree m n) (e w : ℕ) : 0 < widthSum t e w :=
  (axes t e w 0).positive.trans_le (single_le_sum
    (f := fun j => (axes t e w j).width) (fun _ _ => Nat.zero_le _) (mem_univ 0))

theorem lower (t : Tree m n) (e w : ℕ) (y : Vec m → Vec m) (p : Variables m n) :
    (∑ i, (Grid.flat (encode t e y p) i:ℝ)^2) / widthSum t e w ≤
      energy (axes t e w) (indices t e y p) := by
  have h : ∑ i, Grid.norms (encode t e y p) i ≤ ∑ i, indices t e y p i := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := indices _ _ _ _)]
    simp only [indices,Grid.norms,encode,Fin.cons_zero,Fin.cons_succ]
    exact Nat.add_le_add_left (trace_lower _ _ _ _) _
  rw [Grid.flat_square]
  have hh : ∑ i, (Grid.norms (encode t e y p) i:ℝ) ≤ ∑ i, (indices t e y p i:ℝ) := by
    exact_mod_cast h
  apply (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (widthSum t e w:ℝ))).trans
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (axes t e w i).positive)
  exact_mod_cast (single_le_sum (f := fun j => (axes t e w j).width)
    (fun _ _ => Nat.zero_le _) (mem_univ i))
end ECSolve.ShortBox.Window
