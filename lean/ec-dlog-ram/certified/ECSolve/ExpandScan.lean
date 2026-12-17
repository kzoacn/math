import ECSolve.ExpandDense
import ECSolve.ExpandNodes

/-!
# Scanning candidates and assembling scalar replies

The input tables use explicit orders for slots and requests.  The
program first forms the coefficient rows once, tests candidates by
Horner evaluation, and retains the required number of good nodes.
A new vector of scalar bases is formed once per retained node.
-/

namespace ECSolve.Expand.Dense

open Finset Polynomial ECSolve.TraceRead ECSolve.TraceRead.Dense

variable {α β L : Type*}

structure Order (α : Type*) where
  list : List α
  distinct : list.Nodup
  full : ∀ x, x ∈ list

namespace Order

theorem toFinset [Fintype α] [DecidableEq α] (o : Order α) : o.list.toFinset = univ := by
  ext a
  exact iff_of_true (List.mem_toFinset.mpr (o.full _)) (mem_univ _)

theorem length [Fintype α] (o : Order α) : o.list.length = Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup o.distinct, o.toFinset, card_univ]

theorem product [Fintype α] [CommMonoid L] (o : Order α) (f : α → L) :
    (o.list.map f).prod = ∏ i, f i := by
  classical
  rw [← List.prod_toFinset _ o.distinct, o.toFinset]

theorem sum [Fintype α] [AddCommMonoid L] (o : Order α) (f : α → L) :
    (o.list.map f).sum = ∑ i, f i := by
  classical
  rw [← List.sum_toFinset _ o.distinct, o.toFinset]

end Order

def tabulate (f : α → Run β) : List α → Run (List β)
  | [] => ⟨[], 2⟩
  | a :: l =>
    let b := f a
    let r := tabulate f l
    ⟨b.val :: r.val, b.cost + r.cost + 6⟩

theorem tabulate_val (f : α → Run β) (l : List α) :
    (tabulate f l).val = l.map fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [tabulate, ih]

theorem tabulate_cost (f : α → Run β) (l : List α) {C : ℕ} (hf : ∀ a ∈ l, (f a).cost ≤ C) :
    (tabulate f l).cost ≤ 2 + l.length * (C+6) := by
  induction l with
  | nil => simp [tabulate]
  | cons a l ih =>
    have hh := hf a (List.mem_cons_self ..)
    have ht := ih (fun b hb => hf _ (List.mem_cons_of_mem _ hb))
    simp only [tabulate, List.length_cons, add_mul, one_mul]
    omega

theorem keep_val (l : List α) (n : ℕ) : (keep l n).val = l.take n := by
  induction l generalizing n with
  | nil => simp [keep]
  | cons a l ih => cases n <;> simp [keep, ih]

variable [Field L]

def test (x : L) : List (List L) → Run L
  | [] => ⟨1, 2⟩
  | p :: ps =>
    let r := horner x p
    let t := test x ps
    ⟨r.val * t.val, r.cost + t.cost + 6⟩

theorem test_val (x : L) (ps : List (List L)) :
    (test x ps).val = (ps.map fun p => (decode p).eval x).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [test, horner_val, ih]

theorem test_cost (x : L) (ps : List (List L)) {m : ℕ} (h : ∀ p ∈ ps, p.length ≤ m) :
    (test x ps).cost ≤ 2 + ps.length * (7*m + 8) := by
  induction ps with
  | nil => simp [test]
  | cons p ps ih =>
    have hh := h p (List.mem_cons_self ..)
    have ht := ih (fun q hq => h _ (List.mem_cons_of_mem _ hq))
    simp only [test, horner_cost, List.length_cons, add_mul, one_mul]
    omega

section Filter

variable [DecidableEq L]

def sieve (ps : List (List L)) : List L → Run (List L)
  | [] => ⟨[], 2⟩
  | x :: xs =>
    let a := test x ps
    let r := sieve ps xs
    ⟨if a.val ≠ 0 then x :: r.val else r.val, a.cost + r.cost + 8⟩

theorem sieve_val (ps : List (List L)) (pool : List L) :
    (sieve ps pool).val = pool.filter fun x => decide ((test x ps).val ≠ 0) := by
  induction pool with
  | nil => rfl
  | cons x xs ih => simp [sieve, ih, List.filter_cons]

theorem sieve_cost (ps : List (List L)) (pool : List L) {m : ℕ}
    (h : ∀ p ∈ ps, p.length ≤ m) :
    (sieve ps pool).cost ≤ 2 + pool.length * (10 + ps.length * (7*m+8)) := by
  induction pool with
  | nil => simp [sieve]
  | cons x xs ih =>
    have := test_cost x ps h
    simp only [sieve, List.length_cons, add_mul, one_mul]
    omega

def select (n : ℕ) (ps : List (List L)) (pool : List L) : Run (List L) :=
  let a := sieve ps pool
  let b := keep a.val n
  ⟨b.val, a.cost + b.cost + 4⟩

theorem select_val (n : ℕ) (ps : List (List L)) (pool : List L) :
    (select n ps pool).val = (pool.filter fun x => decide ((test x ps).val ≠ 0)).take n := by
  simp only [select, keep_val, sieve_val]

theorem select_len (n : ℕ) (ps : List (List L)) (pool : List L) :
    (select n ps pool).val.length ≤ n := length_keep _ _

theorem select_distinct (n : ℕ) (ps : List (List L)) {pool : List L} (hn : pool.Nodup) :
    (select n ps pool).val.Nodup := by
  rw [select_val]
  exact (hn.filter _).sublist (List.take_sublist ..)

theorem select_cost (n : ℕ) (ps : List (List L)) (pool : List L) {m : ℕ}
    (h : ∀ p ∈ ps, p.length ≤ m) :
    (select n ps pool).cost ≤ pool.length * (10 + ps.length * (7*m+8)) + 5*n + 9 := by
  have h₁ := sieve_cost ps pool h
  have h₂ := cost_keep (sieve ps pool).val n
  simp only [select]
  omega

theorem select_nodes [Fintype β] (K D : ℕ) (o : Order β) (p : β → List L) (pool : List L) :
    (select (nodeCount K D) (o.list.map p) pool).val.toFinset =
      nodes K D pool (decode ∘ p) := by
  have h (x : L) : (test x (o.list.map p)).val = ∏ i, scalar (decode ∘ p) x i := by
    rw [test_val, List.map_map]
    exact o.product _
  simp only [select_val, h, nodes]

end Filter

/-- One callback per element of the requested list. -/
def ask (f : α → Run L) : List α → Run L
  | [] => ⟨0, 2⟩
  | a :: l =>
    let b := f a
    let t := ask f l
    ⟨b.val + t.val, b.cost + t.cost + 6⟩

theorem ask_val (f : α → Run L) (l : List α) : (ask f l).val =
    (l.map fun a => (f a).val).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ask, ih]

theorem ask_cost (f : α → Run L) (l : List α) {C : ℕ} (hf : ∀ a ∈ l, (f a).cost ≤ C) :
    (ask f l).cost ≤ 2 + l.length * (C+6) := by
  induction l with
  | nil => simp [ask]
  | cons a l ih =>
    have hh := hf a (List.mem_cons_self ..)
    have ht := ih (fun b hb => hf _ (List.mem_cons_of_mem _ hb))
    simp only [ask, List.length_cons, add_mul, one_mul]
    omega

def replies (ps : List (List L)) (qs : List α) (f : List L → α → Run L) (x : L) : Run L :=
  let a := tabulate (horner x) ps
  let b := ask (f a.val) qs
  ⟨b.val, a.cost + b.cost + 5⟩

theorem vector_val (o : Order β) (p : β → List L) (x : L) :
    (tabulate (horner x) (o.list.map p)).val = o.list.map (scalar (decode ∘ p) x) := by
  simp only [tabulate_val, List.map_map, Function.comp_def, horner_val]
  rfl

theorem replies_val [Fintype α] (o : Order β) (p : β → List L) (q : Order α)
    (f : List L → α → Run L) (x : L) :
    (replies (o.list.map p) q.list f x).val =
      ∑ a, (f (o.list.map (scalar (decode ∘ p) x)) a).val := by
  simp only [replies, vector_val, ask_val, q.sum]

theorem replies_cost (ps : List (List L)) (qs : List α) (f : List L → α → Run L) (x : L)
    {m C : ℕ} (h : ∀ p ∈ ps, p.length ≤ m)
    (hf : ∀ a ∈ qs, (f (tabulate (horner x) ps).val a).cost ≤ C) :
    (replies ps qs f x).cost ≤ 9 + ps.length * (7*m+8) + qs.length * (C+6) := by
  have h₁ := tabulate_cost (horner x) ps (C := 7*m+2)
    (fun p hp => by rw [horner_cost]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (h p hp)) _)
  rw [show 7*m+2+6 = 7*m+8 by omega] at h₁
  have h₂ := ask_cost (f (tabulate (horner x) ps).val) qs hf
  simp only [replies]
  omega

end ECSolve.Expand.Dense
