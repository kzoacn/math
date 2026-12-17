import ECSolve.PrimitiveHeight
import ECSolve.IntegralPack

/-!
# A polynomial-time program for integral basis completion

A pass carries the running gcd and a dense integer matrix. The program
uses signed extended Euclid on each nonzero new coordinate. The stored
matrix at every prefix has the same height bound as the input column.
The input vector itself determines the dimension, including dimension zero.
-/

namespace ECSolve.Primitive

open DLog.Realization (ZMat)
open TraceCRT.BinaryPT
open Integral Integral.Program
open Matrix

variable {I : Type} {X : I → Tree} {r : I → ℕ} {a b : I → ℤ}
    {z : ∀ t, Fin (r t) → ℤ} {i j : ∀ t, Fin (r t)} {s : ∀ t, ℤ × ZMat (r t)}

theorem gcdA (ha : P X a) (hb : P X b) : P X (fun t => (a t).gcdA (b t)) := by
  have h := ha.natAbs.gcdA hb.natAbs
  exact (ha.isNeg.ite h.ineg h).congr fun _ => (gcdA_eq _ _).symm

theorem gcdB (ha : P X a) (hb : P X b) : P X (fun t => (a t).gcdB (b t)) := by
  have h := ha.natAbs.gcdB hb.natAbs
  exact (hb.isNeg.ite h.ineg h).congr fun _ => (gcdB_eq _ _).symm

theorem identity (hr : P X r) (hs : Small X r) : P X (fun t => (1 : ZMat (r t))) := by
  refine fin_matrix hr hs hr hs ?_
  intro J Y σ _ x y hx hy
  simp only [one_apply]
  exact (hx.eq hy).ite (P.const Y 1) (P.const Y 0)

theorem mix_program (hr : P X r) (hs : Small X r) {M : ∀ t, ZMat (r t)}
    (hM : P X M) (hi : P X i) (hj : P X j) {p q u v : I → ℤ}
    (hp : P X p) (hq : P X q) (hu : P X u) (hv : P X v) :
    P X (fun t => mix (M t) (i t) (j t) (p t) (q t) (u t) (v t)) := by
  refine fin_matrix hr hs hr hs ?_
  intro J Y σ he x y hx hy
  have hm : PF₂ X (fun t a b => M t a b) := fin_matrix_entries hM
  have hxi := hm he hx (hi.pull he)
  have hxj := hm he hx (hj.pull he)
  have hc := ((hp.pull he).imul hxi).iadd ((hq.pull he).imul hxj)
  have hd := ((hu.pull he).imul hxi).iadd ((hv.pull he).imul hxj)
  simp only [mix, updateCol_apply, Pi.add_apply, Pi.smul_apply, col_apply, smul_eq_mul]
  exact (hy.eq (hj.pull he)).ite hd ((hy.eq (hi.pull he)).ite hc (hm he hx hy))

theorem step_program (hr : P X r) (hs : Small X r) (hz : PF X z)
    (hi : P X i) (h : P X s) (hj : P X j) :
    P X (fun t => step (z t) (i t) (s t) (j t)) := by
  have ha := h.fst
  have hb := hz.apply hj
  have hg : P X (fun t => (s t).1.gcd (z t (j t))) := ha.natAbs.gcd hb.natAbs
  have hc : P X (fun t => decide (j t = i t ∨ z t (j t) = 0)) :=
    ((hj.eq hi).bor (hb.eq (P.const X 0))).congr fun _ => (Bool.decide_or _ _).symm
  have hm := mix_program hr hs h.snd hi hj (ha.idivNat hg) (hb.idivNat hg)
    (gcdB ha hb).ineg (gcdA ha hb)
  simp only [step, DLog.FastMatrix.tabulate_eq]
  exact hc.ite h (hg.intCast.pair hm)

theorem finish_program (hr : P X r) (hs : Small X r) (hi : P X i) (h : P X s) :
    P X (fun t => finish (s t) (i t)) := by
  simp only [finish, DLog.FastMatrix.tabulate_eq]
  refine h.fst.isNeg.ite ?_ h.snd
  refine fin_matrix hr hs hr hs ?_
  intro J Y σ he x y hx hy
  have hm : PF₂ X (fun t a b => (s t).2 a b) := fin_matrix_entries h.snd
  simp only [updateCol_apply, Pi.smul_apply, col_apply, smul_eq_mul, neg_one_mul]
  exact (hy.eq (hi.pull he)).ite (hm he hx (hi.pull he)).ineg (hm he hx hy)

/-- Width of the entire serialized state, including all row and list nodes. -/
def passWidth (n b : ℕ) := (b+5) + matrixWidth n n (b+5) + 1

theorem pass_width {n B : ℕ} {v : Fin n → ℤ} (hv : ∀ k, |v k| ≤ (2 : ℤ)^B)
    (u : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    (encode (pass v u l)).width ≤ passWidth n B := by
  rw [width_encode_prod, passWidth]
  refine Nat.succ_le_succ (Nat.add_le_add (width_int_of_bound (pass_gcd_le u l hv)) ?_)
  exact fin_matrix_width _ fun k q => width_int_of_bound
    ((pass_entry_le v u l hl k q).trans (max_le (one_le_pow₀ (by decide)) (hv k)))

theorem passWidth_small (hs : Small X r) {B : I → ℕ} (hb : Small X B) :
    Small X (fun t => passWidth (r t) (B t)) := by
  have h := hb.add (Small.const X 5)
  exact (h.add (matrixWidth_small hs hs h)).succ

theorem abs_le_vector_width {n : ℕ} (v : Fin n → ℤ) (k : Fin n) :
    |v k| ≤ (2 : ℤ)^(encode v).width := by
  have hh := fin_entry_width v k
  rw [width_encode_int] at hh
  have hu : (v k).natAbs.size ≤ (encode v).width := by omega
  have ht := (Nat.lt_size_self (v k).natAbs).le.trans (Nat.pow_le_pow_right (by decide) hu)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast ht

theorem pass_program (hr : P X r) (hs : Small X r) (hz : PF X z) (hi : P X i) :
    P X (fun t => pass (z t) (i t) (List.finRange (r t))) := by
  have hinit := (hz.apply hi).pair (identity hr hs)
  refine (hr.finRange hs).foldl (f := fun t => step (z t) (i t)) hinit ?_ ?_
  · intro J Y σ he u v hu hv
    exact step_program (hr.pull he) (hs.pull he) (hz.pull he) (hi.pull he) hu hv
  · obtain ⟨d, hd⟩ := passWidth_small hs (fin_vec (v := z) hr hs hz).width
    refine ⟨d, fun t m _ => le_trans ?_ (hd t)⟩
    exact pass_width (abs_le_vector_width (z t)) (i t) _
      ((List.nodup_finRange _).sublist (List.take_sublist m _))

/-- Construct the entire matrix with one pass and a final sign correction. -/
theorem extend_matrix (hr : P X r) (hs : Small X r) (hz : PF X z) :
    P X (fun t => DLog.PrimitiveColumn.extend (z t)) := by
  apply ((P.const X 0).nlt hr).branch
  · let J := {t // decide (0 < r t) = true}
    let Y : J → Tree := fun t => X t.1
    have he : TraceCRT.BinaryPT.Sub X Y Subtype.val := .restrict _ _
    have hi : P Y (fun t : J => (⟨0, of_decide_eq_true t.2⟩ : Fin (r t.1))) :=
      (P.const Y 0).finMk _
    have h := pass_program (z := fun t : J => z t.1) (hr.pull he) (hs.pull he) (hz.pull he) hi
    apply (finish_program (hr.pull he) (hs.pull he) hi h).congr
    intro t
    rw [extend_eq, dif_pos (of_decide_eq_true t.2)]
  · apply ((identity hr hs).restrict _).congr
    intro t
    rw [extend_eq, dif_neg (of_decide_eq_false t.2)]

/-- Access any pair of indices through the uniform binary program. -/
theorem extend (hr : P X r) (hs : Small X r) (hz : PF X z) :
    PF₂ X (fun t x y => DLog.PrimitiveColumn.extend (z t) x y) :=
  fin_matrix_entries (extend_matrix hr hs hz)

/-- No dimension or height parameters are needed when the input vector
is already given as a dense finite vector. -/
theorem extend_packed (hz : P X z) : P X (fun t => DLog.PrimitiveColumn.extend (z t)) :=
  extend_matrix (fin_length hz).1 (fin_length hz).2 (fin_entries hz)

end ECSolve.Primitive
