import DLog.MeasuredShortest

/-!
# Ordered frontiers for rational ball enumeration

Each frontier holds the coefficient lists at one depth, in the same order as
the recursive traversal. The nodes already charged and the sizes of the
remaining subtrees always add to the original node count. The energy at a
prefix can be reconstructed by summing its individual contributions.
-/

namespace ECSolve.Shortest

open DLog DLog.ExactBall DLog.GramShortest
open DLog.RationalGeometry (QMat)

variable {n : ℕ} (c : List ℤ → ℚ) (sq : List ℚ) (B : ℚ)

/-- The list stores the most recently assigned coefficient first. -/
def contribution (z : List ℤ) (j : ℕ) : ℚ :=
  sq.getD (z.length - (j + 1)) 0 * ((z.getD j 0 : ℚ) - c (z.drop (j + 1))) ^ 2

theorem state_eq (z : List ℤ) (hz : z.length ≤ sq.length) :
    rationalState c sq B z =
      (sq.drop z.length, B - ∑ j ∈ Finset.range z.length, contribution c sq z j) := by
  induction z with
  | nil => simp [rationalState]
  | cons a z ih =>
    rw [List.length_cons] at hz
    have hf (j : ℕ) : contribution c sq (a :: z) (j + 1) = contribution c sq z j := by
      simp only [contribution, List.length_cons, Nat.succ_sub_succ_eq_sub,
        List.getD_cons_succ, List.drop_succ_cons]
    have ht : z.length < sq.length := hz
    have h0 : contribution c sq (a :: z) 0 = sq[z.length] * ((a : ℚ) - c z) ^ 2 := by
      simp [contribution, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    rw [rationalState, ih ht.le, List.drop_eq_getElem_cons ht, List.length_cons,
      Finset.sum_range_succ', h0, sub_add_eq_sub_sub]
    simp only [hf]

/-- Endpoints are used only on frontiers with further coordinates left. -/
def interval (z : List ℤ) : ℤ × ℕ :=
  let s := rationalState c sq B z
  bounds (c z) (s.1.headD 0) s.2

def children (z : List ℤ) : List (List ℤ) :=
  let p := interval c sq B z
  (List.range p.2).reverse.map (fun j : ℕ => (p.1 + j) :: z)

def level : ℕ → List (List ℤ)
  | 0 => [[]]
  | j + 1 => (level j).flatMap (children c sq B)

def spent : ℕ → ℕ
  | 0 => 0
  | j + 1 => spent j + (level c sq B j).length

theorem children_length (z : List ℤ) :
    (children c sq B z).length = (interval c sq B z).2 := by
  simp [children]

theorem level_length {j : ℕ} {z : List ℤ} (hz : z ∈ level c sq B j) :
    z.length = j := by
  induction j generalizing z with
  | zero =>
    rw [level, List.mem_singleton] at hz
    rw [hz, List.length_nil]
  | succ j ih =>
    rw [level, List.mem_flatMap] at hz
    obtain ⟨w, hw, hm⟩ := hz
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    rw [List.length_cons, ih hw]

theorem state_cons {z : List ℤ} (hz : z.length < sq.length) :
    rationalState c sq B z =
      (sq[z.length] :: sq.drop (z.length + 1), (rationalState c sq B z).2) := by
  rw [state_eq c sq B z hz.le, List.drop_eq_getElem_cons hz]

private theorem rationalInterval_eq_bounds (x q E : ℚ) :
    rationalInterval x q E =
      (Finset.range (bounds x q E).2).map
        (Nat.castEmbedding.trans (addLeftEmbedding (bounds x q E).1)) := by
  unfold bounds rationalInterval
  split <;> simp [integerInterval]

theorem mem_child {z w : List ℤ} (hz : z.length < sq.length)
    (hw : w ∈ children c sq B z) :
    ∃ a : ℤ, w = a :: z ∧
      a ∈ rationalInterval (c z) sq[z.length] (rationalState c sq B z).2 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  refine ⟨_, rfl, ?_⟩
  have hp : interval c sq B z = bounds (c z) sq[z.length] (rationalState c sq B z).2 := by
    rw [interval, state_cons c sq B hz]
    rfl
  rw [rationalInterval_eq_bounds, ← hp, Finset.mem_map]
  exact ⟨k, Finset.mem_range.mpr (List.mem_range.mp (List.mem_reverse.mp hk)), rfl⟩

def cost (z : List ℤ) : ℕ :=
  nodeCount (rationalChoices c sq B) (rationalState c sq B z).1.length z

def charge (xs : List (List ℤ)) : ℕ :=
  (xs.map (cost c sq B)).sum

theorem one_le_cost (z : List ℤ) : 1 ≤ cost c sq B z := by
  unfold cost
  cases (rationalState c sq B z).1.length <;> rw [nodeCount]
  omega

private theorem length_le_charge (xs : List (List ℤ)) : xs.length ≤ charge c sq B xs := by
  induction xs with
  | nil => exact le_rfl
  | cons z xs ih =>
    rw [List.length_cons, charge, List.map_cons, List.sum_cons]
    unfold charge at ih
    have := one_le_cost c sq B z
    omega

theorem cost_expand {z : List ℤ} (hz : z.length < sq.length) :
    cost c sq B z = 1 + charge c sq B (children c sq B z) := by
  obtain ⟨q,t,E,he⟩ : ∃ q t E, rationalState c sq B z = (q :: t, E) :=
    ⟨_, _, _, state_cons c sq B hz⟩
  have hc : rationalChoices c sq B z = rationalInterval (c z) q E := by
    rw [rationalChoices, he]
  have hd (a : ℤ) : cost c sq B (a :: z) =
      nodeCount (rationalChoices c sq B) t.length (a :: z) := by
    rw [cost, rationalState, he]
  have hi : interval c sq B z = bounds (c z) q E := by rw [interval, he]; rfl
  rw [cost, he, List.length_cons, nodeCount, hc, rationalInterval_eq_bounds, Finset.sum_map]
  simp only [charge, children, hi, List.map_map, Function.comp_def, hd, List.map_reverse,
    List.sum_reverse, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Function.Embedding.trans_apply, addLeftEmbedding_apply, Nat.castEmbedding_apply]

private theorem charge_expand (xs : List (List ℤ)) (h : ∀ z ∈ xs, z.length < sq.length) :
    charge c sq B xs = xs.length + charge c sq B (xs.flatMap (children c sq B)) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    have he := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    have hz := cost_expand c sq B (h z List.mem_cons_self)
    unfold charge at *
    rw [List.flatMap_cons, List.length_cons, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append]
    omega

private theorem account (j : ℕ) (hj : j ≤ sq.length) :
    spent c sq B j + charge c sq B (level c sq B j) = rationalVisits c sq B := by
  induction j with
  | zero =>
    simp only [spent, level, charge, cost, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.zero_add, rationalVisits, rationalState]
  | succ j ih =>
    have he := ih (by omega)
    rw [charge_expand c sq B _ (fun z hz => (level_length c sq B hz).trans_lt hj)] at he
    rw [spent, level, Nat.add_assoc]
    exact he

theorem level_bound {j : ℕ} (hj : j ≤ sq.length) :
    spent c sq B j + (level c sq B j).length ≤ rationalVisits c sq B :=
  (Nat.add_le_add_left (length_le_charge c sq B _) _).trans_eq (account c sq B j hj)

theorem interval_count_le {j : ℕ} {z : List ℤ} (hj : j < sq.length)
    (hz : z ∈ level c sq B j) : (interval c sq B z).2 ≤ rationalVisits c sq B := by
  have hle : (children c sq B z).length ≤ (level c sq B (j + 1)).length := by
    rw [level, List.length_flatMap]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  rw [← children_length]
  exact hle.trans ((Nat.le_add_left _ _).trans (level_bound c sq B hj))

theorem nodes_eq :
    spent c sq B sq.length + (level c sq B sq.length).length = rationalVisits c sq B := by
  have done (xs : List (List ℤ)) (h : ∀ z ∈ xs, z.length = sq.length) :
      charge c sq B xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons z xs ih =>
      have he := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      have hz := h z List.mem_cons_self
      unfold charge at he ⊢
      rw [List.map_cons, List.sum_cons, he, cost, state_eq c sq B z hz.le, hz,
        List.drop_length, List.length_nil, nodeCount, List.length_cons, Nat.add_comm]
  rw [← account c sq B sq.length le_rfl, done _ (fun _ => level_length c sq B)]

variable (G : QMat n)

def atNode (best z : List ℤ) : List ℤ :=
  let s := rationalState c sq B z
  GramShortest.visit G c s.1 s.2 z best

private theorem sweep_fold (lo : ℤ) (step : ℤ → List ℤ → List ℤ) (count : ℕ) (b : List ℤ) :
    sweep lo step count b =
      (List.range count).reverse.foldl (fun u (j : ℕ) => step (lo + j) u) b := by
  induction count generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [sweep, ih, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.foldl_cons]

theorem atNode_expand {z : List ℤ} (hz : z.length < sq.length) (b : List ℤ) :
    atNode c sq B G b z =
      (children c sq B z).foldl (atNode c sq B G) b := by
  obtain ⟨q,t,E,he⟩ : ∃ q t E, rationalState c sq B z = (q :: t, E) :=
    ⟨_, _, _, state_cons c sq B hz⟩
  have hi : interval c sq B z = bounds (c z) q E := by rw [interval, he]; rfl
  have hd (u : List ℤ) (a : ℤ) : atNode c sq B G u (a :: z) =
      GramShortest.visit G c t (E - q * ((a : ℚ) - c z) ^ 2) (a :: z) u := by
    rw [atNode, rationalState, he]
  rw [atNode, he, children, hi, List.foldl_map]
  simp only [GramShortest.visit, sweep_fold, hd]

private theorem fold_expand (xs : List (List ℤ)) (h : ∀ z ∈ xs, z.length < sq.length)
    (b : List ℤ) : xs.foldl (atNode c sq B G) b =
      (xs.flatMap (children c sq B)).foldl (atNode c sq B G) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons z xs ih =>
    rw [List.flatMap_cons, List.foldl_append, List.foldl_cons,
      atNode_expand c sq B G (h z List.mem_cons_self)]
    exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) _

private theorem fold_level (j : ℕ) (hj : j ≤ sq.length) (b : List ℤ) :
    (level c sq B j).foldl (atNode c sq B G) b = GramShortest.visit G c sq B [] b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [level, ← fold_expand c sq B G _ (fun z hz => (level_length c sq B hz).trans_lt hj)]
    exact ih (by omega)

/-- The last frontier has exactly the order used for strict incumbent updates. -/
theorem final_fold (b : List ℤ) :
    (level c sq B sq.length).foldl (fun u z => consider G z u) b =
      GramShortest.visit G c sq B [] b := by
  have done (xs : List (List ℤ)) (h : ∀ z ∈ xs, z.length = sq.length) (u : List ℤ) :
      xs.foldl (fun w z => consider G z w) u = xs.foldl (atNode c sq B G) u := by
    induction xs generalizing u with
    | nil => rfl
    | cons z xs ih =>
      have hz := h z List.mem_cons_self
      have he : atNode c sq B G u z = consider G z u := by
        rw [atNode, state_eq c sq B z hz.le, hz, List.drop_length]
        rfl
      rw [List.foldl_cons, List.foldl_cons, he]
      exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) _
  rw [done _ (fun _ => level_length c sq B), fold_level c sq B G _ le_rfl]

end ECSolve.Shortest
