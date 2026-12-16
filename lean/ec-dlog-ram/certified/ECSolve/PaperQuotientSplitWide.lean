import ECSolve.PaperQuotientSplit

namespace ECSolve.FineDigits.Slope
open ECIdentity Joint Finset Digits Duplication
variable {B M g h k n d a b : ℕ} {R : Type*} [CommRing R] {t : R}
  {ι : Type*} [Fintype ι] [LinearOrder ι]

def admissible (b : ℕ) (m : Fin 4) (p : Triple) : Prop :=
  if m.val < 2 then 0 ≤ p.1 ∧ p.2.2 < b else 1 ≤ p.2.1

theorem span_of_degree (l : ℤ) (he : degree l ≤ M) : l ∈ Boxes.spanIdx M := by
  have hh := twice_degree l
  zify at he
  rw [Boxes.spanIdx,mem_Icc]
  constructor
  · by_contra! h
    nlinarith [sq_nonneg ((M:ℤ)+l)]
  · by_contra! h
    nlinarith [sq_nonneg ((M:ℤ)+1-l)]

theorem small_triple {m : Fin 4} {p : Triple} (ha : admissible b m p)
    (he : tExp m p ≤ M) : p ∈ tripleBox M b m := by
  by_cases hm : m.val < 2
  · simp only [admissible,hm,ite_true] at ha
    simp only [tExp,hm,ite_true] at he
    have ht := span_of_degree _ he
    simp only [Boxes.spanIdx,mem_Icc,jIndex] at ht
    simp only [tripleBox,firstInterval,secondInterval,thirdInterval,hm,ite_true,mem_product,
      mem_Icc,mem_range]
    omega
  · simp only [admissible,hm,ite_false] at ha
    simp only [tExp,hm,ite_false] at he
    have hν : p.2.1 ≤ degree (-(p.2.1:ℤ)) := by
      have ht := span_of_degree (-(p.2.1:ℤ)) (le_refl _)
      simp only [Boxes.spanIdx,mem_Icc] at ht
      omega
    have hk := Nat.le_mul_of_pos_left p.2.2 ha
    simp only [tripleBox,firstInterval,secondInterval,thirdInterval,hm,ite_false,mem_product,
      mem_Icc,mem_range]
    exact ⟨span_of_degree _ (by omega),by omega⟩

def side (B M g : ℕ) (m : Fin 4) (p : Triple) (i : Fin (g+2)) (x : R) :=
  (if test B M g m p i then x else 0) - (if test B M g m p (i.val+1) then x else 0)

theorem side_sum (B M g : ℕ) (m : Fin 4) (p : Triple) (x : R) :
    ∑ i : Fin (g+2), side B M g m p i x = x := by
  let f (i : ℕ) := if test B M g m p i then x else 0
  have he := sum_range_sub' f (g+2)
  rw [sum_range] at he
  exact he.trans (by simp [f,test])

variable (B M g : ℕ) (A : Bases R ι a) (b : Fin k → ℕ)
  (v : Fin h → Word n d → ι → ℤ) (w : Fin k → Word n d → ι → ℤ)
  (Q : Fin a → Word n d → ℤ) (s : Mode k) (Ω : Finset (Word n d))

def allowed (p : Point n d h k) := p.1 ∈ Ω ∧ ∀ j, admissible (b j) (s j) (p.2.2 j)

def active (u : Fin k → Fin (g+2)) (p : Point n d h k) :=
  (∀ i, degree (p.2.1 i) ≤ M) ∧
  ∀ j, tExp (s j) (p.2.2 j) ≤ M ∧
    test B M g (s j) (p.2.2 j) (u j) ≠ test B M g (s j) (p.2.2 j) ((u j).val+1)

def part (t : R) (u : Fin k → Fin (g+2)) (p : Point n d h k) :=
  (∏ i, ordinaryTerm t A (v i p.1) (p.2.1 i)) *
  (∏ j, side B M g (s j) (p.2.2 j) (u j)
    (quotientTerm t A (b j) (w j p.1) (s j) (p.2.2 j))) *
  Joint.external A (fun r => Q r p.1)

theorem nonzero_active (ht : t^(M+1) = 0) (u : Fin k → Fin (g+2)) (p : Point n d h k)
    (hn : part B M g A b v w Q s t u p ≠ 0) : active B M g s u p := by
  have hn' := left_ne_zero_of_mul hn
  constructor
  · intro i
    by_contra! he
    apply left_ne_zero_of_mul hn'
    apply prod_eq_zero (mem_univ i)
    simp [ordinaryTerm,pow_eq_zero_of_le he ht]
  intro j
  have hz := right_ne_zero_of_mul hn'
  constructor
  · by_contra! he
    apply hz
    apply prod_eq_zero (mem_univ j)
    simp [side,quotientTerm,tripleTerm,pow_eq_zero_of_le he ht]
  · intro he
    apply hz
    apply prod_eq_zero (mem_univ j)
    simp only [side,he,sub_self]

theorem widening (ht : t^(M+1) = 0)
    (S : (Fin k → Fin (g+2)) → Finset (Point n d h k))
    (ha : ∀ u, ∀ p ∈ S u, allowed b s Ω p)
    (hc : ∀ u, ∀ p ∈ jointBox M h b s Ω, active B M g s u p → p ∈ S u) :
    ∑ p ∈ jointBox M h b s Ω, jointTerm t A b v w Q s p =
      ∑ u : Fin k → Fin (g+2), ∑ p ∈ S u, part B M g A b v w Q s t u p := by
  calc
    _ = ∑ u : Fin k → Fin (g+2), ∑ p ∈ jointBox M h b s Ω, part B M g A b v w Q s t u p := by
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      unfold part
      rw [← sum_mul,← mul_sum]
      let f (j : Fin k) (i : Fin (g+2)) := side B M g (s j) (p.2.2 j) i
        (quotientTerm t A (b j) (w j p.1) (s j) (p.2.2 j))
      rw [← Fintype.prod_sum f]
      simp [f,side_sum,jointTerm]
    _ = _ := by
      refine sum_congr rfl fun u _ => ?_
      apply sum_congr_of_eq_on_inter
      · intro p hp hn
        by_contra he
        exact hn (hc u p hp (nonzero_active B M g A b v w Q s ht u p he))
      · intro p hp hn
        by_contra he
        obtain ⟨ho,hq⟩ := nonzero_active B M g A b v w Q s ht u p he
        obtain ⟨hx,hh⟩ := ha u p hp
        apply hn
        simp only [jointBox,extras,mem_product,Fintype.mem_piFinset]
        exact ⟨hx,fun i => span_of_degree _ (ho i),fun j => small_triple (hh j) (hq j).1⟩
      · intros; rfl

/-- Exact separated summands use at most one affine test per quotient. -/
theorem separated (t : R) (u : Fin k → Fin (g+2)) (p : Point n d h k) :
    part B M g A b v w Q s t u p =
      ∑ signs : Fin k → Bool,
        (∏ i, ordinaryTerm t A (v i p.1) (p.2.1 i)) *
        (∏ j, piece B M g (s j) (p.2.2 j) (u j,signs j)
          (quotientTerm t A (b j) (w j p.1) (s j) (p.2.2 j))) *
        Joint.external A (fun r => Q r p.1) := by
  rw [← sum_mul,← mul_sum]
  let f (j : Fin k) (i : Bool) := piece B M g (s j) (p.2.2 j) (u j,i)
    (quotientTerm t A (b j) (w j p.1) (s j) (p.2.2 j))
  rw [← Fintype.prod_sum f]
  simp [f,piece,side,part,sub_eq_add_neg]

theorem tail_support {m : Fin 4} {p : Triple} (hB : 0 < B)
    (hm : 2 ≤ m.val) (hp : p ∈ tripleBox M a m) (he : tExp m p ≤ M)
    (i : Fin (g+2)) (hd : test B M g m p i ≠ test B M g m p (i.val+1)) :
    (∃ j < g, i.val = j+1 ∧ 2*p.2.1 ≤ B^(j+1) ∧ B^j*(2*p.2.2+1) ≤ 4*M) ∨
    (i.val = g+1 ∧ p.2.1^2 ≤ 2*M ∧ B^g*(2*p.2.2+1) ≤ 4*M) := by
  have hi : i.val ≠ 0 := by
    intro h
    rw [h,zero_add,tail_first B g hm hp he] at hd
    exact hd (by simp [test])
  by_cases hi' : i.val = g+1
  · right
    refine ⟨hi',last hm hp he ?_⟩
    rw [hi'] at hd
    have hf : test B M g m p (g+1+1) = false := by simp [test]
    rw [hf] at hd
    exact Bool.eq_true_of_not_eq_false hd
  let j := i.val - 1
  have hj : j < g := by unfold j; omega
  have hij : i.val = j+1 := by unfold j; omega
  rw [hij] at hd
  have hf : test B M g m p (j+2) = false := by
    by_contra! ht
    have hh := Bool.eq_true_of_not_eq_false ht
    exact hd ((descending hB hj hh).trans hh.symm)
  exact Or.inl ⟨j,hj,hij,middle hj hm hp he (Bool.eq_true_of_not_eq_false
    (fun h => hd (h.trans hf.symm))) hf⟩

end ECSolve.FineDigits.Slope
