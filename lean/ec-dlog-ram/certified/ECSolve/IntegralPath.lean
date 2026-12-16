import ECSolve.IntegralPathBounds
import ECSolve.IntegralStateProgram

/-!
# Uniform computation of a complete rational path

Every suffix of the right fold can be encoded within a polynomial in
the widths of the starting state, the list of moves and the dimension.
This bound is also valid for paths that do not arise in a valid lattice
reduction.
-/

namespace ECSolve.Integral

open Matrix ECSolve.Gauss ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open BinaryEC.ThetaBox hiding encode

namespace Path

variable {d D H L K S : ℕ} {p : QPoint d}

def stateWidth (d H S : ℕ) :=
  let w := vectorWidth (d+1) (Program.ratWidth (H+S))
  w + (w + Program.ratWidth (1+(H+H)+S*2) + 1) + 1

def pathWidth (d H L : ℕ) := stateWidth d (stateDenomBits d H) (H + gainBits (d+1) L * L)

theorem state_width (hd : Denom D H) (hg : StateGrid D p.value)
    (hb : StateBound ((2 : ℝ)^S) p.value) :
    (encode p).width ≤ stateWidth d H S := by
  obtain ⟨ha,hw,hφ⟩ := hg.parameter_bits hb hd.pos hd.size
  have h₁ (i) := ha i (p.a i) rfl
  have h₂ (i) := hw i (p.w i) rfl
  have h₃ := hφ p.φ rfl
  rw [point_width]
  exact Nat.succ_le_succ (Nat.add_le_add
    (axis_width p.a (fun i => width_rat_of_bound (h₁ i).1 (h₁ i).2))
    (Nat.succ_le_succ (Nat.add_le_add
      (axis_width p.w (fun i => width_rat_of_bound (h₂ i).1 (h₂ i).2))
      (width_rat_of_bound h₃.1 h₃.2))))

theorem path_width (path : List (Move d)) (hp : (encode p).width ≤ H)
    (hl : (encode path).width ≤ L) : (encode (push path p)).width ≤ pathWidth d H L := by
  obtain ⟨hg,hb⟩ := path_bound path hp (fun _ hm => (width_encode_of_mem hm).trans hl)
  have hlen := (length_le_width_encode path).trans hl
  have hb' := ((gain_fits (d+1) (Fits.pow_two L)).pow path.length).mono
    (Nat.mul_le_mul_left _ hlen)
  exact state_width (state_denom hp) hg (hb.mono ((Fits.pow_two H).mul hb').2)

end Path

namespace Program

open Path

variable {I : Type} {X : I → Tree} {d H S L : I → ℕ}

theorem ratWidth_small (hh : Small X H) : Small X (fun i => ratWidth (H i)) :=
  ((hh.add (Small.const X 5)).add (hh.add (Small.const X 2))).succ

theorem stateWidth_small (hs : Small X d) (hh : Small X H) (ht : Small X S) :
    Small X (fun i => stateWidth (d i) (H i) (S i)) := by
  have hw := vectorWidth_small hs.succ (ratWidth_small (hh.add ht))
  have hφ := ratWidth_small (((Small.const X 1).add (hh.add hh)).add (ht.mul (Small.const X 2)))
  exact (hw.add (hw.add hφ).succ).succ

theorem pathWidth_small (hs : Small X d) (hh : Small X H) (hl : Small X L) :
    Small X (fun i => pathWidth (d i) (H i) (L i)) := by
  have hu := hh.mul hs.succ
  have hd := (Small.const X 1).add (hu.add (hu.add hh))
  have hg := ((((Small.const X 1).add hl).succ.add (hs.succ.add hl)).succ.add
    (hs.succ.add (hs.succ.add hl))).succ
  exact stateWidth_small hs hd (hh.add (hg.mul hl))

theorem push_program (hd : P X d) (hs : Small X d)
    {path : ∀ i, List (Move (d i))} {p : ∀ i, QPoint (d i)}
    (hpath : P X path) (hp : P X p) : P X (fun i => push (path i) (p i)) := by
  refine hpath.foldr (f := fun _ => Move.apply) hp ?_ ?_
  · intro J Y σ he m x hm hx
    exact move_apply (hd.pull he) (hs.pull he) hm hx
  · obtain ⟨k,hk⟩ := pathWidth_small hs hp.width hpath.width
    exact ⟨k, fun i j _ =>
      (path_width ((path i).drop j) le_rfl (width_encode_drop_le _ j)).trans (hk i)⟩

end Program
end ECSolve.Integral
