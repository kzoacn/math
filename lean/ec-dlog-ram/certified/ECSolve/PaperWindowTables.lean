import ECSolve.PaperWindowFast
import ECSolve.PaperWindowBranch

namespace ECSolve.ShortBox.Window
open Finset Lifted FineDigits.Signed Damping
variable {m n : ℕ}

structure Table where
  max : ℕ
  weight : ℕ → ℚ

def table (m e : ℕ) : Table :=
  let A := radix e
  ⟨cutoff A m,fun i => (allLevel A m).fieldWeight ℚ ⟨min i (cutoff A m),by omega⟩⟩

open Teich.RAM in
def packedTable (m e : ℕ) : Table :=
  let A := radix e
  let l := (packedLevel A m).val
  ⟨cutoff A m, fun i => l.fieldWeight ℚ ⟨min i (cutoff A m),by omega⟩⟩

@[csimp] theorem table_fast : table = packedTable := by
  funext m e
  simp only [packedTable,Teich.RAM.packedLevel_eq,table]

def bound (A m : ℕ) := (A^2+1)*cutoff A m

def Table.axis (t : Table) : Damping.Axis :=
  ⟨t.max+1,by omega,fun j => t.weight j⟩

def count : ℕ → ℕ
  | 0 => 1
  | n+1 => count n + 2

theorem count_eq (n : ℕ) : count n = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,ih]; omega

def tables : {n : ℕ} → Tree m n → ℕ → Fin (count n) → Table
  | _,.point _,_ => fun _ => ⟨0,fun _ => 1⟩
  | _,.step _ J t,e => Fin.cons ⟨bound (radix e) m,fun _ => (-1:ℚ)^J.card⟩
      (Fin.cons (table m e) (tables t (advance e)))

def arguments : {n : ℕ} → Tree m n → ℕ → Vec m → Trail m n → Fin (count n) → ℕ
  | _,.point y,_,x,_ => fun _ => (∑ i, (x i-y i)^2).toNat
  | _,.step I J t,e,x,z => Fin.cons (∑ i ∈ I, (x i)^2).toNat
      (Fin.cons (normSq (residual (radix e) x (z 0))).toNat
        (arguments t (advance e) (next I J x (z 0)) (fun i => z i.succ)))

theorem hit (v : Table) (i : ℤ) :
    v.axis.target i.toNat = if i ≤ (v.max:ℤ) then (v.weight i.toNat:ℂ) else 0 := by
  rw [Axis.target,Table.axis]
  simp only
  split_ifs <;> first | rfl | omega

theorem prepend_value {d : ℕ} (v : Fin d → Table) (a b : Table) (x y : ℤ) (p : Fin d → ℕ) :
    Damping.value (fun i : Fin (d+2) => Table.axis (Fin.cons (α:=fun _ => Table) a (Fin.cons (α:=fun _ => Table) b v) i))
      (Fin.cons x.toNat (Fin.cons y.toNat p)) =
    a.axis.target x.toNat * (b.axis.target y.toNat * Damping.value (fun i => (v i).axis) p) := by
  rw [Damping.value,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Damping.value]

theorem tables_eq (t : Tree m n) (e : ℕ) (x : Vec m) (z : Trail m n) :
    value t e x z = Damping.value (fun i => (tables t e i).axis) (arguments t e x z) := by
  induction t generalizing e x with
  | point y =>
    rw [value,Damping.value]
    change _ = ∏ _ : Fin 1, (Table.axis ⟨0,fun _ => 1⟩).target (∑ i, (x i-y i)^2).toNat
    simp [hit]
  | step I J t ih =>
    rw [value,ih,tables,arguments]
    erw [prepend_value]
    rw [hit,hit]
    simp only [table,bound,Level.fieldWeight,index,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
      Nat.cast_one,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_intCast,
      Rat.cast_natCast]
    split_ifs <;> first | ring1 | tauto
end ECSolve.ShortBox.Window
