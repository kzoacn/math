import ECSolve.PaperFiniteLift

/-! Exact rational elimination for the common-weight systems. One pass
returns a compressed list and a solution whenever the system is consistent. -/
namespace ECSolve.ShortBox.Elimination
open Finset
variable {n : ℕ}
abbrev Row (n : ℕ) := (Fin n → ℚ) × ℚ
abbrev Answer (n : ℕ) := Fin n → ℚ

def eval (x : Answer n) : Row n →ₗ[ℚ] ℚ where
  toFun r := (∑ i, x i*r.1 i) - r.2
  map_add' r s := by simp [mul_add,sum_add_distrib]; ring
  map_smul' a r := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (x _) a,← mul_sum]
    ring

def vanish (L : Row n →ₗ[ℚ] ℚ) (xs : List (Row n)) := ∀ r ∈ xs, L r = 0

@[noinline] def packed (x : Answer n) : Answer n × Unit :=
  let a := Vector.ofFn x
  (fun j => a[j.val],())


@[simp] theorem cache_eq (x : Answer n) : (packed x).1 = x := by
  funext j
  simp [packed]

def freeze (r : Row n) : Row n := ((packed r.1).1,r.2)

@[simp] theorem freeze_eq (r : Row n) : freeze r = r := by simp [freeze]

def erase (i : Fin n) (p r : Row n) : Row n := freeze (r - (r.1 i / p.1 i) • p)

theorem erase_eq (L : Row n →ₗ[ℚ] ℚ) (i : Fin n) (p r : Row n) (h : L p = 0) :
    L (erase i p r) = L r := by simp [erase,h]

def correct (i : Fin n) (p : Row n) (x : Answer n) : Answer n :=
  fun j => x j - if i = j then eval x p / p.1 i else 0

theorem adjust (i : Fin n) (p r : Row n) (x : Answer n) :
    eval (correct i p x) r = eval x r - eval x p / p.1 i * r.1 i := by
  change (∑ j, (x j - if i = j then eval x p / p.1 i else 0)*r.1 j) - r.2 =
    ((∑ j, x j*r.1 j) - r.2) - _
  simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  ring

def pivot (i : Fin n) (xs : List (Row n)) := xs.find? fun r => decide (r.1 i ≠ 0)

def eliminate : List (Fin n) → List (Row n) → List (Row n) × Answer n
  | [], _ => ([],0)
  | i::is, xs =>
    match pivot i xs with
    | none => eliminate is xs
    | some p =>
      let z := eliminate is (xs.map (erase i p))
      (p::z.1,(packed (correct i p z.2)).1)

structure Result (cols : List (Fin n)) (xs : List (Row n)) : Prop where
  count : (eliminate cols xs).1.length ≤ cols.length
  equiv : ∀ L : Row n →ₗ[ℚ] ℚ, vanish L (eliminate cols xs).1 ↔ vanish L xs
  solves : vanish (eval (eliminate cols xs).2) xs

theorem result (cols : List (Fin n)) (xs : List (Row n)) (y : Answer n)
    (hy : vanish (eval y) xs) (hz : ∀ r ∈ xs, ∀ j, j ∉ cols → r.1 j = 0) :
    Result cols xs := by
  induction cols generalizing xs with
  | nil =>
    have h (r) (hr : r ∈ xs) : r = 0 := by
      have he : r.1 = 0 := funext fun j => hz r hr j (by simp)
      have hb := hy r hr
      change (∑ i, y i*r.1 i) - r.2 = 0 at hb
      simp [he] at hb
      exact Prod.ext he hb
    exact ⟨le_rfl,fun L => iff_of_true (by simp [eliminate,vanish])
      (fun r hr => by rw [h r hr,map_zero]),fun r hr => by rw [h r hr,map_zero]⟩
  | cons i is ih =>
    cases he : pivot i xs with
    | none =>
      have hi := List.find?_eq_none.mp he
      have h := ih xs hy (by
        intro r hr j hj
        by_cases e : i = j
        · subst j; simpa using hi r hr
        exact hz r hr j (by simp [hj,Ne.symm e]))
      constructor <;> rw [eliminate,he]
      · exact h.count.trans (Nat.le_succ _)
      · exact h.equiv
      · exact h.solves
    | some p =>
      have hp : p ∈ xs := List.mem_of_find?_eq_some he
      have hn : p.1 i ≠ 0 := by simpa using List.find?_some he
      have zero (r : Row n) : (erase i p r).1 i = 0 := by
        simp [erase,div_mul_cancel₀ _ hn]
      have h := ih (xs.map (erase i p)) (by
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        rw [erase_eq _ _ _ _ (hy p hp),hy s hs]) (by
        intro r hr j hj
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        by_cases e : i = j
        · subst j; exact zero s
        have hj' : j ∉ i::is := by simp [hj,Ne.symm e]
        simp [erase,hz s hs j hj',hz p hp j hj'])
      constructor <;> rw [eliminate,he] <;> dsimp only
      · exact Nat.succ_le_succ h.count
      · intro L
        have iff : ∀ rs, vanish L (p::rs) ↔ L p = 0 ∧ vanish L rs := by simp [vanish]
        rw [iff,h.equiv]
        constructor
        · rintro ⟨h₁,h₂⟩ r hr
          rw [← erase_eq L i p r h₁]
          exact h₂ _ (List.mem_map.mpr ⟨_,hr,rfl⟩)
        · intro h₁
          refine ⟨h₁ p hp,fun r hr => ?_⟩
          obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
          rw [erase_eq _ _ _ _ (h₁ p hp),h₁ s hs]
      · intro r hr
        let x := (eliminate is (xs.map (erase i p))).2
        have he' : eval (correct i p x) p = 0 := by rw [adjust,div_mul_cancel₀ _ hn,sub_self]
        rw [cache_eq,← erase_eq _ i p r he',adjust,zero,mul_zero,sub_zero]
        exact h.solves _ (List.mem_map.mpr ⟨_,hr,rfl⟩)

end ECSolve.ShortBox.Elimination
