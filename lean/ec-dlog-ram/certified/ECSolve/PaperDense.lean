import ECSolve.PaperCounts

/-!
# The dense Lagrange implementation cannot meet the grouped budget

This lower bound is on the existing field/list operation counter. It only
applies to this implementation when the full set of distinct nodes is used.
-/

namespace ECSolve.PaperRate
open Filter TraceCRT.BinaryPT Expand Expand.Dense TraceRead TraceRead.Dense

variable {L : Type*} [Field L] [DecidableEq L]

theorem row_size (x : L) {xs : List L} (hn : xs.Nodup) :
    xs.length ≤ (row x xs).val.length ∧
    (x ∉ xs → xs.length + 1 ≤ (row x xs).val.length) := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hl,he⟩ := ih hn
    simp only [row, List.length_cons]
    split
    · subst y
      exact ⟨he hy, fun h => False.elim (h (List.mem_cons_self ..))⟩
    · rw [update_len]
      exact ⟨Nat.succ_le_succ hl, fun h =>
        Nat.succ_le_succ (he (fun hm => h (List.mem_cons_of_mem _ hm)))⟩

theorem row_square (x : L) (xs : List L) :
    (row x xs).val.length ^ 2 ≤ (row x xs).cost := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih =>
    simp only [row]
    split
    · exact ih.trans (Nat.le_add_right _ _)
    · rw [update_len]
      simp only [update, cost_scale]
      nlinarith

theorem accumulate_lower {xs : List L} (hn : xs.Nodup) (f : L → Run L) (ys : List L) :
    ys.length * xs.length^2 ≤ (accumulate xs f ys).cost := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have h := (Nat.pow_le_pow_left (row_size y hn).1 2).trans (row_square y xs)
    simp only [List.length_cons, Nat.succ_mul, accumulate]
    omega

theorem lagrange_lower (m : ℕ) {xs : List L} (hn : xs.Nodup) (f : L → Run L) :
    xs.length^3 ≤ (lagrange m xs f).cost := by
  rw [pow_succ']
  exact (accumulate_lower hn f xs).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem run_lower {α β : Type*} [Fintype β] {K D : ℕ} {pool : List L}
    (slots : Order β) (init : β → Run (List L)) (queries : Order α)
    (reply : List L → α → Run L) (hn : pool.Nodup)
    (hc : scanCount K D (Fintype.card β) ≤ pool.length)
    (hu : ∀ i, input init i ≠ 0) (hd : ∀ i, (input init i).natDegree ≤ K+1) :
    nodeCount K D ^ 3 ≤ (Dense.run K D pool slots init queries reply).cost := by
  let ps := (tabulate init slots.list).val
  let xs := (select (nodeCount K D) ps pool).val
  have hx : xs.Nodup := select_distinct _ _ hn
  have he : xs.length = nodeCount K D := by
    rw [← List.toFinset_card_of_nodup hx]
    unfold xs ps
    rw [tabulate_val, select_nodes]
    exact nodes_card hn hc hu hd
  have hl := lagrange_lower (K+1) hx (replies ps queries.list reply)
  rw [he] at hl
  exact hl.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem interpolation_exceeds {time : ℕ → ℕ} (ht : Specification.rate time (Real.sqrt 12)) :
    ∀ᶠ q in atTop, ∀ (m : ℕ) (xs : List L) (f : L → Run L),
      xs.Nodup → xs.length = denseNodes (bitSpan q) →
        time q < (lagrange m xs f).cost := by
  filter_upwards [cube_exceeds ht] with q hq
  intro m xs f hn he
  exact hq.trans_le (he ▸ lagrange_lower m hn f : denseNodes (bitSpan q)^3 ≤ _)

end ECSolve.PaperRate
