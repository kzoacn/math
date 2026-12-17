import ECSolve.NormalizeDecode
import ECSolve.BoundsBits

/-!
# Parameter bounds for calling a prefix evaluator

The search passes a variable endpoint together with two constant offsets.
The extra endpoint used for the order tests fits the same digit width.
The bound on the dimension and its powers is taken on the scaled input.
-/

namespace ECSolve.Normalize.Bits
open ECSolve.TraceCRT.BinaryPT ECSolve.Primary ECSolve.Bounds

variable {I : Type} {X : I → Tree} {F : I → Presentation} {B d m q : I → ℕ}

theorem small_blocks_of_le (X : I → Tree) (q : I → ℕ) (h : ∀ i, d i ≤ columns (q i)) :
    Small (scaled X q) (fun i => (d i+1)^(d i+1)) := by
  apply (Small.span_pow_columns X q 2).mono
  intro i
  have ht := (h i).trans (columns_le _)
  have hp := columns_pos (q i)
  exact (Nat.pow_le_pow_left (show d i+1 ≤ bitSpan (q i)+2 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by have := h i; omega))

theorem small_blocks (X : I → Tree) (q : I → ℕ) :
    Small (scaled X q) (fun i => (columns (q i)+1)^(columns (q i)+1)) :=
  small_blocks_of_le X q (fun _ => le_rfl)

/-- A binary program for a prefix at any length fitting the digit word. -/
structure PrefixCost (eval : Evaluator) : Prop where
  program : ∀ {J : Type} {Y : J → Tree} {G : J → Presentation}
      {C : ∀ j, Chart.Input (G j).K} {R k a n : J → ℕ} {u : J → Fin 2 → ℤ},
    P Y G → P Y (fun j => data (C j)) → Sized Y R → Sized Y k →
    Small Y (fun j => (k j+1)^(k j+1)) →
    ∀ hk : ∀ j, 0 < k j, P Y a → ∀ ha : ∀ j, a j < R j ^ k j,
      P Y (fun j => (u j 1,u j 0)) → P Y n → (∀ j, n j < R j ^ k j) →
      P Y (fun j => eval (G j) (C j) (R j) (hk j) (ha j) (u j) (n j))

theorem PrefixCost.callback {eval : Evaluator} (h : PrefixCost eval)
    (hF : P X F) (hB : Sized X B) (hd : Sized X d)
    (hs : Small X (fun i => (d i+1)^(d i+1)))
    (hpos : ∀ i, 0 < d i) (hm : P X m) (hsize : ∀ i, m i < B i ^ d i)
    (hlim : ∀ i, m i+1 < B i ^ d i) :
    Callback X d m (fun i => decode eval (F i) (B i) (hpos i) (hsize i)) := by
  apply OnQueries.callback
  constructor
  intro J Y σ s C _ _ _ _ _ _ hC u _ N hN hn
  exact h.program (C := C) (u := fun _ => u) (hF.pull s) hC (hB.pull s) (hd.pull s)
    (hs.pull s) (fun j => hpos (σ j)) (hm.pull s) (fun j => hsize (σ j))
    (P.const Y (u 1,u 0)) hn (fun j => (hN j).trans_lt (hlim (σ j)))

theorem PrefixCost.scheduled {eval : Evaluator} (h : PrefixCost eval)
    (hF : P X F) (hm : P (scaled X (fun i => (F i).q)) m)
    (hcap : ∀ i, m i ≤ 2*((F i).q+1)) :
    Callback (scaled X (fun i => (F i).q)) (fun i => columns (F i).q) m
      (fun i => decode eval (F i) (oddRadix (F i).q) (columns_pos _)
        ((Nat.lt_succ_self _).trans (oddRadix_capacity (hcap i)))) := by
  have hq := InputBits.order hF
  exact h.callback (hF.scaled _) (sized_radix hq) (sized_columns hq) (small_blocks X _)
    (fun _ => columns_pos _) hm _ (fun i => oddRadix_capacity (hcap i))

end ECSolve.Normalize.Bits
