import ECSolve.HKZWalk

/-!
# Uniform loop and stack bounds

The numerical cap here only supplies a computable loop length under the
polynomial parameterization. The sharper measured bound for the number
of reductions and search nodes is still `ECSolve.HKZ.cost_le`.
-/

namespace ECSolve.HKZ.Machine

open ECSolve.TraceCRT.BinaryPT
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.Kannan (Step)

variable {N n k h : ℕ}

def budget (n : ℕ) := ((n+2)^(n+1))^6

theorem budget_ge (n : ℕ) : (32:ℝ)^n * Real.sqrt n ^ n ≤ (budget n : ℝ) := by
  have hq : Real.sqrt n ≤ (n:ℝ)+2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have h32 : (32:ℝ) ≤ ((n:ℝ)+2)^5 := by
    convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (le_add_of_nonneg_left (Nat.cast_nonneg n)) 5 using 1
    norm_num
  have h : (32:ℝ)*Real.sqrt n ≤ ((n:ℝ)+2)^6 := by
    rw [show 6 = 5+1 from rfl, pow_succ]
    exact mul_le_mul h32 hq (by positivity) (by positivity)
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) h n).trans
  unfold budget
  push_cast
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 6 n]
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by omega)

theorem budget_mono : Monotone budget := by
  intro i j hij
  unfold budget
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left (Nat.add_le_add_right hij 2) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right hij 1))) _

theorem budget_cost {G : QMat n} (hg : Valid G) : DLog.ReductionSpec.cost n G ≤ budget n := by
  exact_mod_cast (DLog.ReductionSpec.cost_le hg).trans (budget_ge n)

theorem budget_nodes {G : QMat (n+3)} (ht : DLog.ReductionSpec.Tail G)
    (ha : 3 * G 0 0 ≤ 4 * G 1 1) : DLog.QuasiNodes.nodes G ≤ budget (n+3) := by
  obtain ⟨R, hr, he, hk, hs⟩ := ht
  have h := (DLog.QuasiNodes.nodes_le_of_test hr he hk hs ha).trans (DLog.QuasiNodes.bound_le _)
  have h6 : (6:ℝ)^(n+3) ≤ 32^(n+3) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact_mod_cast (h.trans (mul_le_mul_of_nonneg_right h6 (by positivity))).trans (budget_ge (n+3))

def changeBits (N b : ℕ) :=
  pathDiag N b + stepBits N + inverseBits N (b*N*N) (pathScale N (b*N*N) 0 b) (pathDiag N b) + 1

def slot (N b : ℕ) := N + qWidth N (callBits N b) + zWidth N (changeBits N b) + 8

def room (G : QMat N) (k : ℕ) (s : Tree) := s.width + (k+1)*slot N (encode G).width

theorem room_min (G : QMat N) (k : ℕ) (s : Tree) :
    s.width + slot N (encode G).width ≤ room G k s :=
  Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _

theorem stack_gram {G : QMat N} {H : QMat k} (hc : Call G H) (hg : Valid G) :
    (encode H).width ≤ qWidth N (callBits N (encode G).width) := by
  have hh := height_of_width hg
  exact (hc.height hh).width.trans (qWidth_mono (hc.depth hh).1 le_rfl)

theorem stack_change {G : QMat N} {H : QMat k} (hc : Call G H) (hg : Valid G)
    {U : ZMat k} (hu : Diag (change H U) (pathDiag N (encode G).width + stepBits k)) :
    (encode U).width ≤ zWidth N (changeBits N (encode G).width) := by
  have hh := height_of_width hg
  have hn := (hc.depth hh).1
  have hi := (hc.height hh).basis hu
  refine hi.width.trans (zWidth_mono hn ?_)
  unfold changeBits
  exact Nat.succ_le_succ (Nat.add_le_add
    (Nat.add_le_add_left (stepBits_mono hn) _) (inverseBits_mono hn le_rfl le_rfl le_rfl))

theorem room_enter {G : QMat N} {H : QMat k} (hc : Call G H) (hg : Valid G) (s : Tree) :
    (enter H s).width ≤ room G k s := by
  have hn := (hc.depth (height_of_width hg)).1
  have hw := stack_gram hc hg
  have hs : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  apply le_trans _ (room_min G k s)
  simp only [enter, Tree.width, slot, Nat.size_zero]
  omega

theorem room_leave {G : QMat N} {H : QMat k} (hc : Call G H) (hg : Valid G) (s : Tree) :
    (leave (DLog.Kannan.reduce k H).matrix s).width ≤ room G k s := by
  have hh := hc.height (height_of_width hg)
  obtain ⟨_, hu, hr⟩ := DLog.ReductionSpec.reduce_correct k H hh.valid
  have hdiag := hh.diag.reduced hu hr
  have hw := stack_change hc hg (hdiag.mono (by unfold stepBits; omega))
  apply le_trans _ (room_min G k s)
  simp only [leave, Tree.width, slot]
  omega

theorem frame_width {G : QMat N} {H : QMat (n+3)} {x : Step (n+3)}
    (hc : Call G H) (hg : Valid G) (ht : TailInput H x) (last : Bool) (s : Tree) :
    (frame last H x.matrix s).width ≤ s.width + slot N (encode G).width := by
  have hn := (hc.depth (height_of_width hg)).1
  have hq := stack_gram hc hg
  have hu := stack_change hc hg (ht.height (hc.height (height_of_width hg))).diag
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hb : last.toNat.size ≤ 1 := Nat.size_le.mpr (by have := Bool.toNat_le last; omega)
  have he : encode last = Tree.num last.toNat := rfl
  simp only [frame, he, Tree.width, slot]
  omega

theorem room_child {G : QMat N} {H : QMat (n+3)} {x : Step (n+3)}
    (hc : Call G H) (hg : Valid G) (ht : TailInput H x) (last : Bool) (s : Tree) :
    room G (n+2) (frame last H x.matrix s) ≤ room G (n+3) s := by
  have hw := frame_width hc hg ht last s
  unfold room
  rw [Nat.succ_mul (n+3)]
  change (frame last H x.matrix s).width + (n+3)*slot N (encode G).width ≤ _
  omega

section Uniform

variable {I : Type} {X : I → Tree} {r b : I → ℕ}

theorem slot_small (hr : Small X r) (hb : Small X b) :
    Small X (fun i => slot (r i) (b i)) := by
  have hd := (hb.mul hr).mul hr
  have hp := Program.pathScale_small hr hd (Small.const X 0) hb
  have hh := Program.pathDiag_small hr hb
  have hq := Program.qWidth_small hr ((hp.add hd).add hh)
  have hz := Program.zWidth_small hr
    (((hh.add (Program.stepBits_small hr)).add (Program.inverseBits_small hr hd hp hh)).succ)
  exact ((hr.add hq).add hz).add (Small.const X 8)

theorem room_small {G : ∀ i, QMat (r i)} (hr : Small X r) (hG : P X G) :
    Small X (fun i => room (G i) (r i) (.num 1)) :=
  (Small.const X (Tree.num 1).width).add (hr.succ.mul (slot_small hr hG.width))

end Uniform
end ECSolve.HKZ.Machine
