import ECSolve.PaperSphereLiftProject

namespace ECSolve.ShortBox.Teich.RAM
open Primary Polynomial Finset TraceRead
variable (B : Presentation) (N : ℕ) {d : ℕ}

def diff (q e h : ℕ) (nodes : Fin (d+1) → B.K) (v : Fin (d+1) → Word) :=
  Vector.ofFn fun i : Fin d =>
    mul B q (inverseDifference B q e h (nodes i.succ) (nodes 0))
      (subtract B q (v i.succ) (v 0))

def divided (q e h cap : ℕ) : {n : ℕ} → (Fin (n+1) → B.K) → (Fin (n+1) → Word) →
    Vector Word cap
  | 0,_,v => Vector.ofFn fun i => if i.val = 0 then v 0 else 0
  | _+1,nodes,v =>
    let u := diff B q e h nodes v
    let t := divided q e h cap (fun i => nodes i.succ) (fun i => u[i.val])
    let b := liftWord B q e (nodes 0)
    Vector.ofFn fun i =>
      subtract B q (if hi : i.val = 0 then v 0 else t[i.val-1])
        (mul B q b t[i.val])

theorem diff_eq (nodes : Fin (d+1) → B.K) (v : Fin (d+1) → Word)
    (y : Fin (d+1) → RingAt B N) (hy : ∀ i, value B N (v i) = y i) (i : Fin d) :
    value B N (diff B (precision B N) (B.p^height B N) (height B N) nodes v)[i.val] =
      (differences B N nodes y)[i.val] := by
  unfold diff differences
  rw [Vector.getElem_ofFn,Vector.getElem_ofFn,mul_value B N rfl,
    inverseDifference_eq,subtract_eq,hy,hy]

theorem divided_eq (cap : ℕ) (nodes : Fin (d+1) → B.K) (v : Fin (d+1) → Word)
    (y : Fin (d+1) → RingAt B N) (hy : ∀ i, value B N (v i) = y i)
    (k : ℕ) (hk : k < cap) :
    value B N (divided B (precision B N) (B.p^height B N) (height B N) cap nodes v)[k] =
      (interpolateAt B N nodes y).coeff k := by
  induction d generalizing k with
  | zero =>
    rw [divided,Vector.getElem_ofFn,interpolateAt,coeff_C]
    split <;> simp_all [zero_value]
  | succ d ih =>
    let u := diff B (precision B N) (B.p^height B N) (height B N) nodes v
    have huv := diff_eq B N nodes v y hy
    have he := ih (fun i => nodes i.succ) (fun i => u[i.val])
      (fun i => (differences B N nodes y)[i.val]) huv
    rw [divided,Vector.getElem_ofFn,subtract_eq,mul_value B N rfl,lift_value B N rfl,
      he k hk,interpolateAt]
    dsimp only
    rw [sub_mul,coeff_add,coeff_sub,coeff_C_mul,coeff_C]
    cases k with
    | zero => simp [hy,sub_eq_add_neg]
    | succ k =>
      simp only [Nat.succ_ne_zero,↓reduceDIte,↓reduceIte,Nat.add_sub_cancel,
        coeff_X_mul,zero_add]
      rw [he k (by omega)]

end ECSolve.ShortBox.Teich.RAM
