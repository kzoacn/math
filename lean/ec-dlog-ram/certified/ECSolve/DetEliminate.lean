import ECSolve.DetHeight

/-!
# Gaussian elimination with a uniform minor bound

The scalar in a state contains all signed pivots already taken. After a
nonzero pivot every minor of the remaining Schur complement, multiplied
by the new scalar, is up to sign a scaled minor of the previous matrix.
Thus the same bit bound works at every depth. A zero first column resets
the state to zero and the program continues for the prescribed number
of iterations.
-/

namespace ECSolve.Det.Eliminate

open Integral

variable {n k H : ℕ}

abbrev State (n : ℕ) := ℚ × Square n

def value (s : State n) := s.1 * s.2.det

def pivot (M : Square (n+1)) : Option (Fin (n+1)) :=
  (List.finRange (n+1)).find? (fun i => !(decide (M i 0 = 0)))

def permute (M : Square (n+1)) (p : Fin (n+1)) : Square (n+1) :=
  M.submatrix (Equiv.swap 0 p) id

def schur (M : Square (n+1)) : Square n :=
  Matrix.of fun i j => M i.succ j.succ - (M i.succ 0 / M 0 0) * M 0 j.succ

def takePivot (s : State (n+1)) (p : Fin (n+1)) : State n :=
  let M := permute s.2 p
  let z := s.1 * M 0 0
  (if p = 0 then z else -z, schur M)

def reduce (s : State (n+1)) : State n :=
  (pivot s.2).elim (0, 0) (takePivot s)

theorem pivot_some {M : Square (n+1)} {p : Fin (n+1)} (h : pivot M = some p) :
    permute M p 0 0 ≠ 0 := by
  simpa [permute] using List.find?_some h

theorem pivot_none {M : Square (n+1)} (h : pivot M = none) : M.det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro i
  simpa using List.find?_eq_none.mp h i (List.mem_finRange i)

theorem schur_det {M : Square (n+1)} (hp : M 0 0 ≠ 0) :
    M.det = M 0 0 * (schur M).det := by
  let c (i : Fin (n+1)) := if i = 0 then 0 else -(M i 0 / M 0 0)
  let A : Square (n+1) := Matrix.of fun i j => M i j + c i * M 0 j
  have hd : A.det = M.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  rw [← hd, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · have he : A.submatrix Fin.succ Fin.succ = schur M := by
      ext i j
      simp [A, c, schur, sub_eq_add_neg]
    rw [Fin.succAbove_zero, he]
    simp [A, c]
  · intro i _ hi
    simp [A, c, hi, div_mul_cancel₀ _ hp]
  · simp

theorem reduce_value (s : State (n+1)) : value (reduce s) = value s := by
  unfold reduce
  cases h : pivot s.2 with
  | none => simp [value, pivot_none h]
  | some p =>
    let A := permute s.2 p
    have hd : A 0 0 * (schur A).det =
        ((Equiv.Perm.sign (Equiv.swap 0 p) : ℤ) : ℚ) * s.2.det :=
      (schur_det (pivot_some h)).symm.trans (Matrix.det_permute (Equiv.swap 0 p) s.2)
    change (if p = 0 then s.1 * A 0 0 else -(s.1 * A 0 0)) * (schur A).det = _
    by_cases hp : p = 0
    · rw [if_pos hp, mul_assoc, hd, hp]
      simp [value]
    · rw [if_neg hp, neg_mul, mul_assoc, hd, Equiv.Perm.sign_swap (Ne.symm hp)]
      simp [value]

def extend (e : Fin k → Fin n) : Fin (k+1) → Fin (n+1) :=
  Fin.cases 0 (fun i => (e i).succ)

theorem schur_minor {M : Square (n+1)} (hp : M 0 0 ≠ 0) (e f : Fin k → Fin n) :
    (M.submatrix (extend e) (extend f)).det =
      M 0 0 * ((schur M).submatrix e f).det := by
  let A := M.submatrix (extend e) (extend f)
  have ha : A 0 0 = M 0 0 := by simp [A, extend]
  have he : schur A = (schur M).submatrix e f := by
    ext i j
    simp [schur, A, extend]
  change A.det = _
  rw [schur_det (ha ▸ hp : A 0 0 ≠ 0), he, ha]

structure Bound (s : State n) (H : ℕ) : Prop where
  zero : s.1 = 0 → s.2 = 0
  minors : ∀ k ≤ n, ∀ e f : Fin k → Fin n, RatBound (s.1 * (s.2.submatrix e f).det) H

theorem bound_zero (H : ℕ) : RatBound 0 H :=
  ⟨by simp, by simpa using (Nat.one_le_two_pow (n := H))⟩

theorem initial_bound {M : Square n} (hM : ∀ i j, RatBound (M i j) H) :
    Bound (1, M) (detBits n H) := by
  refine ⟨by simp, ?_⟩
  intro k hk e f
  simpa using minor_bound hM hk e f

theorem Bound.take {s : State (n+1)} (hb : Bound s H)
    {p : Fin (n+1)} (h : pivot s.2 = some p) : Bound (takePivot s p) H := by
  have hp := pivot_some h
  have hz : s.1 ≠ 0 := by
    intro he
    apply hp
    rw [hb.zero he]
    rfl
  constructor
  · intro he
    have hn := mul_ne_zero hz hp
    simp only [takePivot] at he
    split at he
    · exact (hn he).elim
    · exact (hn (neg_eq_zero.mp he)).elim
  · intro k hk e f
    have hm := hb.minors (k+1) (Nat.succ_le_succ hk)
      ((Equiv.swap 0 p) ∘ extend e) (extend f)
    change RatBound (s.1 * ((permute s.2 p).submatrix (extend e) (extend f)).det) H at hm
    rw [schur_minor hp, ← mul_assoc] at hm
    simp only [takePivot]
    split
    · exact hm
    · rw [neg_mul]
      exact neg_bound hm

theorem Bound.reduce {s : State (n+1)} (hb : Bound s H) : Bound (reduce s) H := by
  unfold Eliminate.reduce
  cases h : pivot s.2 with
  | none =>
    refine ⟨fun _ => rfl, ?_⟩
    intro k _ e f
    simp only [Option.elim_none, zero_mul]
    exact bound_zero H
  | some p => exact hb.take h

theorem Bound.scalar {s : State n} (hb : Bound s H) : RatBound s.1 H := by
  have h := hb.minors 0 (Nat.zero_le n) Fin.elim0 Fin.elim0
  rwa [Matrix.det_fin_zero, mul_one] at h

theorem Bound.entry {s : State n} (hb : Bound s H) (i j : Fin n) :
    RatBound (s.2 i j) (H + H) := by
  by_cases hz : s.1 = 0
  · rw [hb.zero hz, Matrix.zero_apply]
    exact bound_zero _
  · have h := hb.minors 1 (Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
      (fun _ => i) (fun _ => j)
    rw [Matrix.det_fin_one, Matrix.submatrix_apply] at h
    exact unscale_bound h hb.scalar hz

end ECSolve.Det.Eliminate
