import ECSolve.IntegralRat
import Mathlib.Algebra.BigOperators.Fin

/-!
# Uniform summation and multiplication of exact rational tables

Every suffix fold fits a linear multiple of the original table width.
This gives binary programs for variable-length sums and products without
a separate growth hypothesis on the entries.
-/

namespace ECSolve.Integral

open ECSolve.TraceCRT.BinaryPT

structure RatBound (q : ℚ) (H : ℕ) : Prop where
  num : q.num.natAbs ≤ 2^H
  den : q.den ≤ 2^H

namespace RatBound

variable {q r : ℚ} {H K : ℕ}

theorem of_width (q : ℚ) : RatBound q (encode q).width := by
  rw [width_encode_rat, width_encode_int, width_encode_nat]
  exact ⟨(Nat.size_le.mp (by omega)).le, (Nat.size_le.mp (by omega)).le⟩

theorem width (hq : RatBound q H) : (encode q).width ≤ (H+5)+(H+2)+1 := by
  apply width_rat_of_bound _ hq.den
  rw [← Int.natCast_natAbs]
  exact_mod_cast hq.num

theorem mono (hq : RatBound q H) (hle : H ≤ K) : RatBound q K := by
  have he := Nat.pow_le_pow_right (n := 2) (by decide) hle
  exact ⟨hq.num.trans he, hq.den.trans he⟩

theorem of_mkRat {a : ℤ} {d : ℕ} (ha : a.natAbs ≤ 2^H) (hd : d ≤ 2^H) (hp : 0 < d) :
    RatBound (mkRat a d) H := by
  have hn : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  obtain ⟨c,hc,he⟩ := Rat.num_den_mk hn (Rat.mkRat_eq_divInt a d)
  have hz : 0 < c.natAbs := Int.natAbs_pos.mpr fun h => hn (by rw [he,h,zero_mul])
  rw [hc, Int.natAbs_mul] at ha
  have hm := congrArg Int.natAbs he
  rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at hm
  exact ⟨(Nat.le_mul_of_pos_left _ hz).trans ha,
    (Nat.le_mul_of_pos_left _ hz).trans (hm.ge.trans hd)⟩

theorem mul (hq : RatBound q H) (hr : RatBound r K) : RatBound (q*r) (H+K) := by
  rw [Rat.mul_def']
  refine of_mkRat ?_ ?_ (Nat.mul_pos q.den_pos r.den_pos)
  · rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hq.num hr.num
  · rw [pow_add]
    exact Nat.mul_le_mul hq.den hr.den

theorem add (hq : RatBound q H) (hr : RatBound r K) : RatBound (q+r) (H+K+1) := by
  rw [Rat.add_def']
  refine of_mkRat ?_ ?_ (Nat.mul_pos q.den_pos r.den_pos)
  · apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      pow_succ, pow_add, mul_two, Nat.mul_comm r.num.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul hq.num hr.den) (Nat.mul_le_mul hq.den hr.num)
  · apply (Nat.mul_le_mul hq.den hr.den).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)

theorem sum (xs : List ℚ) : RatBound xs.sum (encode xs).width := by
  induction xs with
  | nil => exact ⟨by decide, by decide⟩
  | cons x xs ih =>
    rw [List.sum_cons, width_encode_cons]
    exact (of_width x).add ih

theorem prod (xs : List ℚ) : RatBound xs.prod (encode xs).width := by
  induction xs with
  | nil => exact ⟨by decide, by decide⟩
  | cons x xs ih =>
    rw [List.prod_cons, width_encode_cons]
    exact ((of_width x).mul ih).mono (Nat.le_succ _)

end RatBound

end ECSolve.Integral

namespace ECSolve.TraceCRT.BinaryPT.P

open ECSolve.Integral

variable {I : Type} {X : I → Tree} {xs : I → List ℚ} {n : I → ℕ}

private theorem rat_fold_width (hxs : P X xs) (fold : List ℚ → ℚ)
    (h : ∀ ys, RatBound (fold ys) (encode ys).width) :
    ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (fold ((xs i).drop j))).width ≤ ((X i).width + 2)^k := by
  have hs := hxs.width
  obtain ⟨k,hk⟩ := ((hs.add (Small.const X 5)).add (hs.add (Small.const X 2))).succ
  exact ⟨k, fun i j _ => ((h _).mono (width_encode_drop_le (xs i) j)).width.trans (hk i)⟩

theorem qsum (hxs : P X xs) : P X (fun i => (xs i).sum) := by
  refine hxs.sum (P.const X (0 : ℚ)) ?_ (rat_fold_width hxs List.sum RatBound.sum)
  intro J Y σ _ a b ha hb
  exact ha.qadd hb

theorem qprod (hxs : P X xs) : P X (fun i => (xs i).prod) := by
  refine hxs.prod (P.const X (1 : ℚ)) ?_ (rat_fold_width hxs List.prod RatBound.prod)
  intro J Y σ _ a b ha hb
  exact ha.qmul hb

theorem qsumFin (hn : P X n) (hs : Small X n) {f : ∀ i, Fin (n i) → ℚ}
    (hf : PF X f) : P X (fun i => ∑ j, f i j) :=
  (hn.ofFn hs hf).qsum.congr fun _ => List.sum_ofFn

theorem qprodFin (hn : P X n) (hs : Small X n) {f : ∀ i, Fin (n i) → ℚ}
    (hf : PF X f) : P X (fun i => ∏ j, f i j) :=
  (hn.ofFn hs hf).qprod.congr fun _ => List.prod_ofFn

theorem qsumRange (hn : P X n) (hs : Small X n) {f : I → ℕ → ℚ}
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → P Y j → P Y (fun t => f (σ t) (j t))) :
    P X (fun i => ∑ j ∈ Finset.range (n i), f i j) := by
  apply (hn.tabulate hs hf).qsum.congr
  intro i
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem qprodRange (hn : P X n) (hs : Small X n) {f : I → ℕ → ℚ}
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → P Y j → P Y (fun t => f (σ t) (j t))) :
    P X (fun i => ∏ j ∈ Finset.range (n i), f i j) := by
  apply (hn.tabulate hs hf).qprod.congr
  intro i
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]

theorem qpairSum {ys : I → List (ℚ × ℚ)} (hys : P X ys) :
    P X (fun i => (ys i).sum) := by
  have h₁ : P X (fun i => (ys i).map Prod.fst) :=
    hys.map (fun {_ _ _} _ {_} _ hx => hx.fst)
  have h₂ : P X (fun i => (ys i).map Prod.snd) :=
    hys.map (fun {_ _ _} _ {_} _ hx => hx.snd)
  apply (h₁.qsum.pair h₂.qsum).congr
  intro i
  induction ys i with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ← ih]
    rfl

theorem qpairSumFin (hn : P X n) (hs : Small X n) {f : ∀ i, Fin (n i) → ℚ × ℚ}
    (hf : PF X f) : P X (fun i => ∑ j, f i j) :=
  (hn.ofFn hs hf).qpairSum.congr fun _ => List.sum_ofFn

theorem qpairSumRange (hn : P X n) (hs : Small X n) {f : I → ℕ → ℚ × ℚ}
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → P Y j → P Y (fun t => f (σ t) (j t))) :
    P X (fun i => ∑ j ∈ Finset.range (n i), f i j) := by
  apply (hn.tabulate hs hf).qpairSum.congr
  intro i
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

end ECSolve.TraceCRT.BinaryPT.P
