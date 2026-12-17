import ECSolve.PaperWindowSchedule

namespace ECSolve.ShortBox.Window
open Finset Lifted FineDigits.Signed ECIdentity.ShortWindow
variable {m n : ℕ}

inductive Tree (m : ℕ) : ℕ → Type
  | point (y : Vec m) : Tree m 0
  | step {n : ℕ} (I J : Finset (Fin m)) (t : Tree m n) : Tree m (n+1)

abbrev Trail (m n : ℕ) := Fin n → Pair m

def next (I J : Finset (Fin m)) (x : Vec m) (z : Pair m) := select I J x z.1

def prepend (q : Σ _ : Pair m, Trail m n) : Trail m (n+1) :=
  Fin.cons q.1 q.2

theorem prepend_inj : Function.Injective (prepend (m:=m) (n:=n)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hs : a = c := by simpa [prepend] using congrFun h 0
  have ht : b = d := funext fun i => by simpa [prepend] using congrFun h i.succ
  rw [hs,ht]

def support : {n : ℕ} → Tree m n → ℕ → Vec m → Finset (Trail m n)
  | _, .point _, _, _ => {0}
  | _, .step I J t,e,x =>
    let A := radix e
    ((shells A (cutoff A m) x).sigma fun z =>
      support t (advance e) (next I J x z)).image prepend

noncomputable def value : {n : ℕ} → Tree m n → ℕ → Vec m → Trail m n → ℂ
  | _, .point y,_,x,_ => if (∑ i, (x i-y i)^2) ≤ 0 then 1 else 0
  | _, .step I J t,e,x,z =>
    let A := radix e
    let H := cutoff A m
    if (∑ i ∈ I, (x i)^2) ≤ ((A:ℤ)^2+1)*H ∧ normSq (residual A x (z 0)) ≤ H then
      (allLevel A m).fieldWeight ℂ (index H (residual A x (z 0))) *
        ((-1:ℂ)^J.card * value t (advance e) (next I J x (z 0)) (fun j => z j.succ))
    else 0

theorem outside (t : Tree m n) (e : ℕ) (x : Vec m) (z : Trail m n)
    (hz : z ∉ support t e x) : value t e x z = 0 := by
  induction t generalizing e x with
  | point y => exact (hz (mem_singleton.mpr (Subsingleton.elim z 0))).elim
  | @step n I J t ih =>
    rw [value]
    dsimp only
    split
    next h =>
      rw [ih (advance e) _ _ ?_,mul_zero,mul_zero]
      intro hh
      apply hz
      rw [support]
      refine mem_image.mpr ⟨⟨z 0,fun j => z j.succ⟩,mem_sigma.mpr
        ⟨(mem_shells _ _ _ _).mpr h.2,hh⟩,?_⟩
      funext i
      cases i using Fin.cases <;> simp [prepend]
    · rfl

noncomputable def compile : (n e : ℕ) → (Expansion.expand (build ℂ m n e)).ι → Tree m n
  | 0,_,i => .point i
  | n+1,e,i => .step i.1 i.2.1 (compile n (advance e) i.2.2)

theorem compile_eq (n e : ℕ) (i : (Expansion.expand (build ℂ m n e)).ι) (x : Vec m) :
    (Expansion.expand (build ℂ m n e)).value i x =
      ∑ z ∈ support (compile n e i) e x, value (compile n e i) e x z := by
  induction n generalizing e x with
  | zero => erw [compile,support,sum_singleton]; rfl
  | succ n ih =>
    let A := radix e
    let H := cutoff A m
    let t := compile (m := m) n (advance e) i.2.2
    change (if (∑ j ∈ i.1, (x j)^2) ≤ ((A:ℤ)^2+1)*H then
      ∑ z ∈ shells A H x, (allLevel A m).fieldWeight ℂ (index H (residual A x z)) *
        ((-1:ℂ)^i.2.1.card * (Expansion.expand (build ℂ m n (advance e))).value
          i.2.2 (next i.1 i.2.1 x z)) else 0) = _
    rw [compile,support,sum_image prepend_inj.injOn,sum_sigma]
    split
    next hh =>
      refine sum_congr rfl fun u hu => ?_
      erw [ih (advance e) i.2.2,mul_sum,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      have he := (mem_shells _ _ _ _).mp hu
      simp only [value,prepend,Fin.cons_zero,Fin.cons_succ]
      rw [ite_eq_left ⟨hh,he⟩]
    next hh =>
      symm
      refine sum_eq_zero fun u _ => sum_eq_zero fun z _ => ?_
      rw [value]
      exact ite_eq_right (fun h => hh h.1)
end ECSolve.ShortBox.Window
