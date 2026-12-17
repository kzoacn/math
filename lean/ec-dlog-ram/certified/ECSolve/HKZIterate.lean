import ECSolve.HKZPotential

/-!
# A bounded state representation of the LLL and Gauss loops

The state consists of an integer change of basis and a stop flag. The
active Gram matrix can always be recovered from the saved change and
the original input. The execution agrees with the rational algorithm
at every fuel limit, even if the limit is too small for reduction.
-/

namespace ECSolve.HKZ

open Matrix ECSolve.TraceCRT.BinaryPT
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.ReductionSpec (change_one change_mul)
open DLog.RationalLLL (clearedPotential fuel sweep readTable iterate)

variable {n h : ℕ} {δ : ℚ}

abbrev LState (n : ℕ) := ZMat n × Bool

def update (T : ZMat n) (p : PassData n) : LState n :=
  match p.2 with
  | none => (T * p.1, true)
  | some (i,j) => (T * p.1.submatrix id (Equiv.swap i j), false)

def advance (δ : ℚ) (G : QMat n) (u : LState n) : LState n :=
  if u.2 then u else update u.1 (passData δ (change G u.1))

theorem advance_stop (δ : ℚ) (G : QMat n) (T : ZMat n) : advance δ G (T,true) = (T,true) := rfl

theorem advance_eq (δ : ℚ) (G : QMat n) (m : ℕ) (T : ZMat n) :
    ((advance δ G)^[m] (T,false)).1 = readTable (iterate δ m (change G T) T) := by
  induction m generalizing T with
  | zero =>
    rw [iterate, DLog.RationalLLL.read_store]
    rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, iterate]
    simp only [advance, Bool.false_eq_true, ↓reduceIte, update, passData]
    cases hv : (sweep δ (change G T)).violation with
    | none =>
      rw [Function.iterate_fixed (advance_stop δ G _), DLog.RationalLLL.read_store,
        DLog.RationalLLL.sparseMul_int]
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [DLog.FastMatrix.tabulate_eq, DLog.RationalLLL.sparseChange_eq,
        DLog.RationalLLL.sparseMul_int, ← change_mul]
      exact ih _

theorem run_eq_advance (δ : ℚ) (G : QMat n) :
    readTable (DLog.RationalLLL.run δ G) = ((advance δ G)^[fuel G] (1,false)).1 := by
  rw [advance_eq, change_one, DLog.RationalLLL.run, DLog.FastMatrix.tabulate_eq]

/-- The potential need only be bounded during active passes. -/
structure LInvariant (G : QMat n) (h : ℕ) (u : LState n) : Prop where
  unit : IsUnit u.1
  diag : Diag (change G u.1) (h+(n+fuel G))
  active : u.2 = false → clearedPotential G u.1 ≤ (2:ℚ)^(fuel G)

theorem LInvariant.initial {G : QMat n} (hg : Valid G) (hh : Diag G h) :
    LInvariant G h (1,false) := by
  refine ⟨isUnit_one, ?_, fun _ => initial_potential hg⟩
  simp only [change_one]
  exact hh.mono (Nat.le_add_right _ _)

private theorem diag_swap {G : QMat n} {M : ZMat n} (hh : Diag (change G M) h)
    (i j : Fin n) : Diag (change G (M.submatrix id (Equiv.swap i j))) h := by
  intro k
  have hk := hh (Equiv.swap i j k)
  simp only [change, DLog.FastMatrix.tabulate_eq] at hk ⊢
  exact hk

theorem LInvariant.step {G : QMat n} {u : LState n} (hs : LInvariant G h u)
    (hg : Valid G) (hd : δ ≤ 1) : LInvariant G h (advance δ G u) := by
  rw [advance]
  split
  · exact hs
  rename_i ht
  have hp := hs.active (Bool.eq_false_iff.mpr ht)
  have hb := bounded_pass hg hs.unit hp δ
  have hm : IsUnit (readTable (sweep δ (change G u.1)).cols) := by
    rw [isUnit_iff_isUnit_det, DLog.RationalLLL.sweep_det]
    exact isUnit_one
  simp only [update, passData]
  cases hv : (sweep δ (change G u.1)).violation with
  | none =>
    refine ⟨hs.unit.mul hm, ?_, by simp⟩
    rw [change_mul]
    exact hb.mono (Nat.le_add_left _ _)
  | some p =>
    obtain ⟨i,j⟩ := p
    refine ⟨hs.unit.mul (DLog.RationalLLL.swap_isUnit hm i j), ?_,
      fun _ => (exchange_drop hg hs.unit hd hv).trans hp⟩
    rw [change_mul]
    exact (diag_swap hb i j).mono (Nat.le_add_left _ _)

theorem advance_invariant {G : QMat n} (hg : Valid G) (hh : Diag G h) (hd : δ ≤ 1)
    (m : ℕ) : LInvariant G h ((advance δ G)^[m] (1,false)) := by
  induction m with
  | zero => exact LInvariant.initial hg hh
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step hg hd

def iterateWidth (n h b : ℕ) :=
  zWidth n (h+(n+b)+inverseBits n (h*n*n) 0 h+1) + 2 + 1

theorem advance_width {G : QMat n} (hg : Valid G) (hd : δ ≤ 1) (m : ℕ) :
    (encode ((advance δ G)^[m] (1,false))).width ≤
      iterateWidth n (encode G).width (fuel G) := by
  have hs := height_of_width hg
  have hi := advance_invariant hg hs.diag hd m
  rw [width_encode_prod]
  refine Nat.succ_le_succ (Nat.add_le_add (hs.basis hi.diag).width ?_)
  rw [width_encode_bool]
  exact Nat.succ_le_succ (Bool.toNat_le _)

end ECSolve.HKZ
