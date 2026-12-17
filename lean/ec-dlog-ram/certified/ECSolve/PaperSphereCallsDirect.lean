import ECSolve.PaperSphereCallsAnalytic
import ECSolve.PaperSphereWeightTable
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset Damping FineDigits PaperRate TraceCRT.BinaryPT
open Windows ECIdentity.ShortWindow
open ECIdentity.HalfGrid (Choice Choices)
variable {l d m n N H J : ℕ}

theorem extend_aff {f : Aff l} (hf : f.Height H) (k : ℕ) : (extendAff k f).Height H := by
  refine ⟨fun i => ?_,hf.constant⟩
  cases i using Fin.addCases <;> simp only [extendAff,Fin.append_left,Fin.append_right]
  · exact LLL.rb_zero _
  · exact hf.linear _

theorem extend_quad {f : Quad l} (hf : f.Height H) (k : ℕ) : (extendQuad k f).Height H := by
  refine ⟨fun i j => ?_,fun i => ?_,hf.constant⟩
  · cases i using Fin.addCases <;> simp only [extendQuad,Fin.append_left,Fin.append_right]
    · exact LLL.rb_zero _
    cases j using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
    · exact LLL.rb_zero _
    · exact hf.form _ _
  cases i using Fin.addCases <;> simp only [extendQuad,Fin.append_left,Fin.append_right]
  · exact LLL.rb_zero _
  · exact hf.linear _

theorem choice_height {f : Aff l} {a : ℤ} {L : ℕ} (hf : f.Height H)
    (ha : a.natAbs ≤ 2^H) (hl : L ≤ 2^H) (hj : J ≤ H) (c : Choice J) :
    (leftRow (normalizeRow f a L) c).Height (4*H+5) ∧
    (rightRow (normalizeRow f a L) c).Height (4*H+6) := by
  have hu : (normalizeRow f a L).Height (3*H+3) :=
    (((hf.add (Aff.Height.const ((LLL.rb_neg (rb_int ha)).add rb_half))).scale
      (LLL.rb_div rb_one (LLL.rb_nat hl)))).mono (by omega)
  have ht : (leftRow (normalizeRow f a L) c).Height (4*H+5) := by
    rcases c with _|⟨i,b⟩
    · exact hu.mono (by omega)
    have hb : RatBound ((2:ℚ)^(i.val+1)) H := by
      simpa using LLL.rb_nat (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i.val+1 ≤ H by omega))
    cases b
    · exact (hu.scale hb).mono (by omega)
    · exact ((hu.add (Aff.Height.const (LLL.rb_neg rb_one))).scale hb).mono (by omega)
  refine ⟨ht,?_⟩
  unfold rightRow
  split
  · exact (ht.scale rb_half).mono (by omega)
  · exact (ht.add (Aff.Height.const (LLL.rb_neg rb_one))).mono (by omega)

def room (H : ℕ) := 1024*(H+1)^2

variable {w : Fin d → Interval} {M t : ℕ} {S : Squares l N} {Q : Quad l} {F : Row l d}
structure RawLimit (S : Squares l N) (Q : Quad l) (F : Row l d) (w : Fin d → Interval)
    (M t H : ℕ) : Prop where
  large : 32 ≤ H
  dim : d+d ≤ H
  size : N ≤ H
  mass : t ≤ H
  exponent : 2^Damping.exponent w M t ≤ H
  input : S.Height H
  phase : Q.Height H
  forms : ∀ i, (F i).Height H
  left : ∀ i, (starts w i).natAbs ≤ 2^H
  length : ∀ i, lengths w i ≤ 2^H
  levels : ∀ i, scales w M t i ≤ H

theorem in_room : H ≤ room H := by unfold room; nlinarith

theorem selected_height (h : RawLimit S Q F w M t H)
    (C : Choices (scales w M t)) : (selected C F w n).Height (room H) := by
  have h1 : 4*H+6 ≤ room H := by unfold room; nlinarith
  have hx := fun i => choice_height (h.forms i) (h.left i) (h.length i) (h.levels i) (C i)
  exact ⟨fun i => extend_aff ((hx i).1.mono (by omega)) _,
    fun i => extend_aff ((hx i).2.mono h1) _,
    fun _ => (Aff.Height.coord _).mono (Nat.zero_le _),
    fun _ => (Aff.Height.coord _).mono (Nat.zero_le _)⟩

theorem signed_height (h : RawLimit S Q F w M t H)
    (C : Choices (scales w M t)) : (signPhase C Q).Height (room H) := by
  have hs (i) : RatBound (signArg (C i)) 1 := by
    rcases C i with _|⟨k,_|_⟩
    · exact LLL.rb_zero _
    · exact LLL.rb_zero _
    · exact rb_half
  apply (h.phase.add (Quad.Height.affine (Aff.Height.const (LLL.rb_sum _ hs)))).mono
  have hd := h.dim
  unfold room
  nlinarith

end ECSolve.ShortBox.Window
