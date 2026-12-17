import ECSolve.IntegralGaussPack
import ECSolve.GaussGrid

/-!
# Binary encoding of dependent plan labels

The finite-bound proofs are erased. A plan stores one optional natural
and two signs per axis. The first rational matrix of the plan is
computed directly from these labels and the integer data.
-/

namespace ECSolve.Integral

open ECSolve.Gauss ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open BinaryEC.Smoothing (Tag Plan)
open BinaryEC.ThetaPoisson (codes widthCode)

variable {n d B : ℕ} {K : Ax d → ℕ}

def eraseTag : Tag n → Option (ℕ × Bool × Bool)
  | none => none
  | some (k,s,t) => some (k.val,s,t)

theorem encode_eraseTag (x : Tag n) : encode (eraseTag x) = encode x := by
  rcases x with _ | ⟨k,s,t⟩ <;> rfl

theorem eraseTag_injective (n : ℕ) : Function.Injective (eraseTag (n := n)) := by
  intro x y h
  apply encode_injective
  rw [← encode_eraseTag x, ← encode_eraseTag y, h]

def erasePlan (c : Plan K) (a : Ax d) := eraseTag (c a)

instance : Pack (Plan K) := ⟨fun c => encode (erasePlan c)⟩

instance : FaithfulPack (Plan K) where
  inj := by
    intro c e h
    have he : erasePlan c = erasePlan e := encode_injective h
    funext a
    exact eraseTag_injective _ (congrFun he a)

theorem tag_width (x : Tag n) (hn : n ≤ B) : (encode x).width ≤ B+10 := by
  rcases x with _ | ⟨k,s,t⟩
  · rw [width_encode_none]; omega
  · simp only [width_encode_some, width_encode_prod, width_encode_fin, width_encode_bool]
    have h := Nat.size_le.mpr ((k.isLt.trans_le hn).trans Nat.lt_two_pow_self)
    have := Bool.toNat_le s
    have := Bool.toNat_le t
    omega

theorem plan_width (c : Plan K) (h : ∀ a, K a ≤ B) :
    (encode c).width ≤ vectorWidth (d+1) (B+10) := by
  apply axis_width (erasePlan c)
  intro a
  rw [erasePlan, encode_eraseTag]
  exact tag_width (c a) (h a)

namespace Program

variable {I : Type} {X : I → Tree} {n d B m : I → ℕ}
    {K : ∀ i, Ax (d i) → ℕ} {c : ∀ i, Plan (K i)}
    {a : ∀ i, Ax (d i)} {x : ∀ i, Tag (n i)}

theorem plan_data (hc : P X c) : P X (fun i => erasePlan (c i)) := hc

theorem plan_make (h : P X (fun i => erasePlan (c i))) : P X c := h

theorem plan_entry (hc : P X c) (ha : P X a) : P X (fun i => c i (a i)) :=
  (axis_entry (plan_data hc) ha).of_encode fun _ => encode_eraseTag _

theorem plan_bounded (hs : Small X d) (hb : Small X B) (hK : ∀ i a, K i a ≤ B i) :
    BinaryPT.Bounded X (fun i => Plan (K i)) :=
  BinaryPT.Bounded.of_small (vectorWidth_small hs.succ (hb.add (Small.const X 10)))
    (fun i z => plan_width z (hK i))

theorem width_code (hn : Small X n) (hx : P X x) :
    P X (fun i => widthCode (x i)) := by
  apply hx.optionCases
  · intro J Y σ _ he
    exact (P.const Y 1).congr fun j => by rw [he j]; rfl
  · intro J Y σ h a he ha
    have hb := (hn.pull h).mono (g := fun t => (a t).1.val+1) (fun t => (a t).1.isLt)
    exact ((P.const Y 2).npow ha.fst.finVal.succ hb).congr fun j => by rw [he j]; rfl

theorem codes_program (hd : P X d) (hs : Small X d)
    (hb : Small X B) (hK : ∀ i a, K i a ≤ B i) (hc : P X c) :
    P X (fun i => codes (c i)) := by
  refine axis_vec hd hs ?_
  intro J Y σ he v hv
  exact width_code ((hb.pull he).mono fun j => hK (σ j) (v j)) (plan_entry (hc.pull he) hv)

theorem first_program (hd : P X d) (hs : Small X d)
    {A : ∀ i, ZMat (d i)} {b u : ∀ i, Ax (d i) → ℕ}
    (hA : P X A) (hm : P X m) (hb : P X b) (hu : P X u) :
    P X (fun i => Table.first (A i) (m i) (b i) (u i)) := by
  simp only [Table.first, tab_eq]
  refine axis_matrix hd hs ?_
  intro J Y σ he v w hv hw
  have hr := (axis_matrix_entries hA he hv hw).qint.qdiv (hm.pull he).qnat
  have hq := (axis_entries hu he hw).qnat.qdiv (axis_entries hb he hw).qnat
  have hi := (hv.eq hw).ite (hq.qpow (P.const Y 2) (Small.const Y 2)) (P.const Y (0 : ℚ))
  exact hr.pair hi

end Program
end ECSolve.Integral
