import DLog.PrimitiveColumn
import ECSolve.TraceCRTLists

/-!
# Row heights throughout integral basis completion

The distinguished column records an entry divided by the running gcd.
The next column to be mixed is still a coordinate vector. Its row in
the distinguished column is zero. Consequently the two summands in
each new entry have disjoint row support, and the Bézout coefficient
that multiplies the distinguished column costs at most the running gcd.
-/

namespace ECSolve.Primitive

open DLog.Realization (ZMat)
open DLog
open ECSolve.TraceCRT.BinaryPT (bezout_abs_le)
open Matrix

variable {n : ℕ}

theorem gcdA_eq (a b : ℤ) :
    a.gcdA b = if a < 0 then -a.natAbs.gcdA b.natAbs else a.natAbs.gcdA b.natAbs := by
  cases a with
  | ofNat m => rw [if_neg (show ¬ Int.ofNat m < 0 from not_lt.mpr (Int.natCast_nonneg m))]; rfl
  | negSucc m => rw [if_pos (Int.negSucc_lt_zero m)]; rfl

theorem gcdB_eq (a b : ℤ) :
    a.gcdB b = if b < 0 then -a.natAbs.gcdB b.natAbs else a.natAbs.gcdB b.natAbs := by
  cases b with
  | ofNat m => rw [if_neg (show ¬ Int.ofNat m < 0 from not_lt.mpr (Int.natCast_nonneg m))]; rfl
  | negSucc m => rw [if_pos (Int.negSucc_lt_zero m)]; rfl

theorem abs_gcdA_le (a b : ℤ) : |a.gcdA b| ≤ max 1 |b| := by
  have h := (bezout_abs_le a.natAbs b.natAbs).1
  rw [gcdA_eq]
  split <;> simp only [abs_neg, Int.abs_eq_natAbs] <;> exact_mod_cast h

theorem abs_gcdB_le (a b : ℤ) : |a.gcdB b| ≤ max 1 |a| := by
  have h := (bezout_abs_le a.natAbs b.natAbs).2
  rw [gcdB_eq]
  split <;> simp only [abs_neg, Int.abs_eq_natAbs] <;> exact_mod_cast h

/-- Expose the internal column operations of DLog's completion routine.
The equality in `extend_eq` is by definitional reduction. -/
def mix (M : ZMat n) (i j : Fin n) (p q u v : ℤ) : ZMat n :=
  (M.updateCol i (p • M.col i + q • M.col j)).updateCol j (u • M.col i + v • M.col j)

def step (z : Fin n → ℤ) (i : Fin n) (s : ℤ × ZMat n) (j : Fin n) : ℤ × ZMat n :=
  if j = i ∨ z j = 0 then s
  else
    let g := (Int.gcd s.1 (z j) : ℤ)
    (g, FastMatrix.tabulate
      (mix s.2 i j (s.1 / g) (z j / g) (-s.1.gcdB (z j)) (s.1.gcdA (z j))))

def pass (z : Fin n → ℤ) (i : Fin n) (l : List (Fin n)) : ℤ × ZMat n :=
  l.foldl (step z i) (z i, 1)

def finish (s : ℤ × ZMat n) (i : Fin n) : ZMat n :=
  if s.1 < 0 then FastMatrix.tabulate (s.2.updateCol i ((-1 : ℤ) • s.2.col i)) else s.2

theorem extend_eq (z : Fin n → ℤ) :
    DLog.PrimitiveColumn.extend z =
      if h : 0 < n then finish (pass z ⟨0,h⟩ (List.finRange n)) ⟨0,h⟩ else 1 := rfl

private structure Bound (z : Fin n → ℤ) (i : Fin n) (l : List (Fin n)) (s : ℤ × ZMat n) :
    Prop where
  column : ∀ j, j ≠ i → j ∉ l → ∀ k, s.2 k j = if k = j then 1 else 0
  row : ∀ j, j ≠ i → j ∉ l → s.2 j i = 0
  pivot : ∀ k, max 1 |s.1| * |s.2 k i| ≤ max 1 |z k|
  rest : ∀ k q, q ≠ i → |s.2 k q| ≤ max 1 |z k|

private theorem initial_bound (z : Fin n → ℤ) (i : Fin n) : Bound z i [] (z i, 1) := by
  refine ⟨fun _ _ _ _ => Matrix.one_apply, ?_, ?_, ?_⟩
  · intro j h _
    simp [h]
  · intro k
    by_cases h : k = i <;> simp [Matrix.one_apply, h]
  · intro k q _
    by_cases h : k = q <;> simp [Matrix.one_apply, h]

private theorem Bound.advance {z : Fin n → ℤ} {i j : Fin n} {l : List (Fin n)}
    {s : ℤ × ZMat n} (h : Bound z i l s) (hj : j ∉ l) :
    Bound z i (l ++ [j]) (step z i s j) := by
  have old (k : Fin n) (hk : k ∉ l ++ [j]) : k ∉ l ∧ k ≠ j := by simpa using hk
  rw [step]
  split
  · exact ⟨fun k hi hk => h.column k hi (old k hk).1,
      fun k hi hk => h.row k hi (old k hk).1, h.pivot, h.rest⟩
  · rename_i ha
    obtain ⟨hji, hz⟩ := not_or.mp ha
    have hc := h.column j hji hj
    have hr := h.row j hji hj
    have hg : (Int.gcd s.1 (z j) : ℤ) ≠ 0 := fun he =>
      hz (Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp he)).2
    simp only [FastMatrix.tabulate_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq hu k
      simp only [mix, updateCol_ne (old q hu).2, updateCol_ne hq]
      exact h.column q hq (old q hu).1 k
    · intro q hq hu
      obtain ⟨hm, hn⟩ := old q hu
      simp only [mix, updateCol_ne (Ne.symm hji), updateCol_self, Pi.add_apply, Pi.smul_apply,
        col_apply, smul_eq_mul, h.row q hq hm, hc q, if_neg hn, mul_zero, add_zero]
    · intro k
      rw [max_eq_right (Int.one_le_abs hg), ← abs_mul]
      simp only [mix, updateCol_ne (Ne.symm hji), updateCol_self, Pi.add_apply, Pi.smul_apply,
        col_apply, smul_eq_mul, mul_add, ← mul_assoc, Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _),
        Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _), hc k]
      by_cases hkj : k = j
      · subst k
        simp [hr]
      · rw [if_neg hkj, mul_zero, add_zero, abs_mul]
        exact (mul_le_mul_of_nonneg_right (le_max_right 1 _) (abs_nonneg _)).trans (h.pivot k)
    · intro k q hq
      by_cases hu : q = j
      · subst q
        simp only [mix, updateCol_self, Pi.add_apply, Pi.smul_apply, col_apply, smul_eq_mul, hc k]
        by_cases hkj : k = j
        · subst k
          simpa only [hr, mul_zero, zero_add, if_true, mul_one] using abs_gcdA_le s.1 (z j)
        · rw [if_neg hkj, mul_zero, add_zero, abs_mul, abs_neg]
          exact (mul_le_mul_of_nonneg_right (abs_gcdB_le _ _) (abs_nonneg _)).trans (h.pivot k)
      · simp only [mix, updateCol_ne hu, updateCol_ne hq]
        exact h.rest k q hq

private theorem pass_bound (z : Fin n → ℤ) (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    Bound z i l (pass z i l) := by
  induction l using List.reverseRecOn with
  | nil => exact initial_bound z i
  | append_singleton l j ih =>
    have hn := List.nodup_append_comm.mp hl
    rw [List.singleton_append, List.nodup_cons] at hn
    rw [pass, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (ih hn.2).advance hn.1

/-- The entries of every matrix during a pass have a row-specific bound.
This holds even when some initial entries, or all of them, vanish. -/
theorem pass_entry_le (z : Fin n → ℤ) (i : Fin n) (l : List (Fin n)) (hl : l.Nodup)
    (k q : Fin n) : |(pass z i l).2 k q| ≤ max 1 |z k| := by
  have h := pass_bound z i l hl
  by_cases hq : q = i
  · subst q
    exact (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)).trans (h.pivot k)
  · exact h.rest k q hq

theorem pass_gcd_le {z : Fin n → ℤ} (i : Fin n) (l : List (Fin n)) {M : ℤ}
    (hz : ∀ k, |z k| ≤ M) : |(pass z i l).1| ≤ M := by
  induction l using List.reverseRecOn with
  | nil => exact hz i
  | append_singleton l j ih =>
    rw [pass, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
    split
    · exact ih
    · rename_i ha
      refine le_trans ?_ (hz j)
      simp only [Int.gcd_eq_natAbs, abs_of_nonneg (Int.natCast_nonneg _), Int.abs_eq_natAbs]
      exact_mod_cast Nat.gcd_le_right _ (Int.natAbs_pos.mpr (not_or.mp ha).2)

theorem finish_abs (s : ℤ × ZMat n) (i k q : Fin n) :
    |finish s i k q| = |s.2 k q| := by
  rw [finish]
  split
  · by_cases h : q = i <;> simp [h]
  · rfl

/-- No height increase is needed to complete any integer column. -/
theorem entry_bound (z : Fin n → ℤ) (k q : Fin n) :
    |DLog.PrimitiveColumn.extend z k q| ≤ max 1 |z k| := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  rw [extend_eq, dif_pos hn, finish_abs]
  exact pass_entry_le z _ _ (List.nodup_finRange n) k q

theorem extend_entries {z : Fin n → ℤ} {b : ℕ} (hz : ∀ k, |z k| ≤ (2 : ℤ)^b)
    (k q : Fin n) : |DLog.PrimitiveColumn.extend z k q| ≤ (2 : ℤ)^b :=
  (entry_bound z k q).trans (max_le (one_le_pow₀ (by decide)) (hz k))

end ECSolve.Primitive
