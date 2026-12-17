import ECSolve.HKZLoop

/-!
# Polynomial bit bounds for every recursive Gram input

The loop and final shortest-vector test determine all recursive calls.
The common denominator D is fixed along a path. The sum of the exponents
added to P is bounded by the rank times a bound for a single projection.
-/

namespace ECSolve.HKZ

open Matrix
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.Kannan (Step save project)
open DLog.RationalLLL (lll)
open BinaryEC.ThetaBox (FractionBits)

variable {N n k d p h : ℕ}

/-- First matrix in the optional final LLL step. -/
def finalMatrix (G : QMat (n+3)) : ZMat (n+3) :=
  let y := output G
  let z := DLog.GramShortest.search (change G y.matrix)
  DLog.FastMatrix.tabulate (y.matrix * DLog.PrimitiveColumn.extend z)

def finalInput (G : QMat (n+3)) : Step (n+3) :=
  let M := finalMatrix G
  save (M * lll (change G M)) (output G).finished

def finalNeeded (G : QMat (n+3)) : Prop :=
  DLog.GramShortest.search (change G (output G).matrix) ≠ DLog.GramShortest.first (n+3)

/-- Both sites that recursively reduce the projected Gram matrix. -/
inductive TailInput (G : QMat (n+3)) : Step (n+3) → Prop
  | loop {f : ℕ} {x : Step (n+3)} (hl : Loop G (f+1) x) : TailInput G x
  | finish (hf : finalNeeded G) : TailInput G (finalInput G)

/-- A call reachable from the original reduction, at any rank. -/
inductive Call {N : ℕ} (G : QMat N) : {k : ℕ} → QMat k → Prop
  | root : Call G G
  | child {n : ℕ} {H : QMat (n+3)} {x : Step (n+3)}
      (parent : Call G H) (entry : TailInput H x) :
      Call G (project (change H x.matrix))

theorem finalMatrix_unit {G : QMat (n+3)} (hg : Valid G) : IsUnit (finalMatrix G) := by
  simp only [finalMatrix, DLog.FastMatrix.tabulate_eq]
  exact (output_ready hg).2.1.mul (DLog.PrimitiveColumn.extend_unit _)

theorem TailInput.bound {G : QMat (n+3)} {x : Step (n+3)} (ht : TailInput G x)
    (hg : Valid G) (hh : Diag G h) :
    IsUnit x.matrix ∧ x.finished = true ∧ Diag (change G x.matrix) (h+stepBits (n+3)) := by
  cases ht with
  | loop hl => exact hl.entry hg hh
  | finish =>
    have hu := finalMatrix_unit hg
    have hf : (finalInput G).finished = (output G).finished := rfl
    refine ⟨?_, hf.trans (output_ready hg).1, ?_⟩
    · rw [finalInput, DLog.Kannan.save_matrix]
      exact hu.mul (DLog.RationalLLL.lll_isUnit _)
    · rw [finalInput, DLog.Kannan.save_matrix]
      exact (hh.lll_after hg hu).mono (by unfold stepBits; omega)

theorem TailInput.height {G : QMat (n+3)} {x : Step (n+3)} (ht : TailInput G x)
    (hs : Height G d p h) : Height (change G x.matrix) d p (h+stepBits (n+3)) := by
  obtain ⟨hu, _, hh⟩ := ht.bound hs.valid hs.diag
  exact hs.rebase hu hh

/-- Upper bounds for the squared-length exponent and the projection multiplier
exponent anywhere in the reduction tree of a rank N input. -/
def pathDiag (N h : ℕ) := h + N * stepBits N

def pathScale (N d p h : ℕ) := p + N * (d + pathDiag N h)

private theorem path_step {n N h : ℕ} (hn : n+1 ≤ N) :
    h + (N-(n+1)) * stepBits N + stepBits (n+1) ≤ h + (N-n) * stepBits N := by
  rw [show N-n = N-(n+1)+1 by omega, Nat.add_mul, one_mul, ← Nat.add_assoc]
  exact Nat.add_le_add_left (stepBits_mono hn) _

private theorem path_top (n N h : ℕ) : h + (N-n)*stepBits N ≤ pathDiag N h :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

theorem Call.depth {G : QMat N} {H : QMat k} (hc : Call G H) (hs : Height G d p h) :
    k ≤ N ∧ Height H d (p+(N-k)*(d+pathDiag N h)) (h+(N-k)*stepBits N) := by
  induction hc with
  | root => exact ⟨le_rfl, by simpa only [Nat.sub_self, zero_mul, add_zero] using hs⟩
  | @child n H x _ ht ih =>
    obtain ⟨hn, hp⟩ := ih
    have hb := ht.height hp
    have hu := path_step (h := h) hn
    have hu' := hu.trans (path_top (n+2) N h)
    change h + (N-(n+3))*stepBits N + stepBits (n+3) ≤ pathDiag N h at hu'
    refine ⟨by omega, hb.project.mono le_rfl ?_ hu⟩
    rw [show N-(n+2) = N-(n+3)+1 by omega, Nat.add_mul, one_mul]
    omega

theorem Call.height {G : QMat N} {H : QMat k} (hc : Call G H) (hs : Height G d p h) :
    Height H d (pathScale N d p h) (pathDiag N h) := by
  obtain ⟨_, hh⟩ := hc.depth hs
  exact hh.mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
    (path_top k N h)

def callBits (N h : ℕ) : ℕ := pathScale N (h*N*N) 0 h + h*N*N + pathDiag N h

/-- Fraction widths at each recursive input, under only the original
positive-definiteness and per-entry numerator and denominator bounds. -/
theorem call_entries {G : QMat N} {H : QMat k} (hc : Call G H)
    (hs : (G.map (fun x => (x : ℝ)))ᵀ = G.map (fun x => (x : ℝ)))
    (hp : BinaryEC.ThetaBox.Definite (G.map (fun x => (x : ℝ))))
    (hb : ∀ i j, FractionBits (G i j) h) (i j : Fin k) :
    FractionBits (H i j) (callBits N h) :=
  (hc.height (height_of_entries (valid_of_definite hs hp) hb)).entries i j

end ECSolve.HKZ
