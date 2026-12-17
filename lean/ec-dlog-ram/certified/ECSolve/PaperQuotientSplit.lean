import ECSolve.PaperFineTheta

/-! Slope cuts on the actual four quotient boxes. Modes 0 and 1 already
implement the paired zero slice. In mode 3 the signed coordinates are
(-ν,-k-1), so the reflected comparison is strict. -/
namespace ECSolve.FineDigits.Slope
open ECIdentity Joint Finset Digits
variable {R : Type*} [CommRing R] {B g M b h k d a : ℕ}

def score (B M j : ℕ) (m : Fin 4) (ν k : ℤ) : ℤ :=
  if m.val < 2 then -1 else
    8*M*ν - (B:ℤ)^(2*j)*(2*k+1) - (if m.val = 2 then 0 else 1)

theorem affine (B M j : ℕ) (m : Fin 4) :
    ∃ c e f : ℤ, ∀ ν k, score B M j m ν k = c + e*ν + f*k := by
  unfold score
  split
  · exact ⟨-1,0,0,by intros; ring⟩
  · refine ⟨-(B:ℤ)^(2*j) - (if m.val = 2 then 0 else 1),8*M,-2*(B:ℤ)^(2*j),?_⟩
    intros
    ring

def test (B M g : ℕ) (m : Fin 4) (p : Triple) (i : ℕ) : Bool :=
  if i = 0 then true else if g+1 < i then false else
    decide (0 ≤ score B M (i-1) m p.2.1 p.2.2)

abbrev Choice (g : ℕ) := Fin (g+2) × Bool

def piece (B M g : ℕ) (m : Fin 4) (p : Triple) (q : Choice g) (x : R) : R :=
  if q.2 then (if test B M g m p q.1 then x else 0)
  else -(if test B M g m p (q.1+1) then x else 0)

theorem telescope (B M g : ℕ) (m : Fin 4) (p : Triple) (x : R) :
    ∑ q : Choice g, piece B M g m p q x = x := by
  let f (i : ℕ) := if test B M g m p i then x else 0
  rw [Fintype.sum_prod_type]
  have he := sum_range_sub' f (g+2)
  rw [sum_range] at he
  simp only [Fintype.sum_bool,piece,ite_true,Bool.false_eq_true,ite_false,← sub_eq_add_neg]
  exact he.trans (by simp [f,test])

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

theorem split_joint (B M g : ℕ) (t : R) (A : Bases R ι a) (b : Fin k → ℕ)
    (v : Fin h → Word n d → ι → ℤ) (w : Fin k → Word n d → ι → ℤ)
    (Q : Fin a → Word n d → ℤ) (s : Mode k) (p : Point n d h k) :
    jointTerm t A b v w Q s p =
      ∑ q : Fin k → Choice g,
        (∏ i, ordinaryTerm t A (v i p.1) (p.2.1 i)) *
        (∏ j, piece B M g (s j) (p.2.2 j) (q j)
          (quotientTerm t A (b j) (w j p.1) (s j) (p.2.2 j))) *
        Joint.external A (fun r => Q r p.1) := by
  rw [← sum_mul,← mul_sum]
  let f (j : Fin k) (q : Choice g) := piece B M g (s j) (p.2.2 j) q
    (quotientTerm t A (b j) (w j p.1) (s j) (p.2.2 j))
  rw [← Fintype.prod_sum f]
  simp [f,telescope,jointTerm]

theorem count (g : ℕ) {Y : ℕ} {w : Word Y d} {j : ℕ} (hj : j < (schedule w).length) :
    Fintype.card (Fin (Edge.quotientCount w j) → Choice g) ≤ ((g+2)*2)^d := by
  simp only [Choice,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  exact Nat.pow_le_pow_right (by positivity) (Edge.counts hj).2.1

variable {m : Fin 4} {p : Triple}

theorem tail_energy (hm : 2 ≤ m.val) (hp : p ∈ tripleBox M b m)
    (he : tExp m p ≤ M) :
    1 ≤ p.2.1 ∧ p.2.1*(2*p.2.2+1) ≤ 2*M := by
  have hv := (mem_product.mp (mem_product.mp hp).2).1
  simp only [secondInterval,ite_eq_right (not_lt.mpr hm),mem_Icc] at hv
  simp only [tExp,ite_eq_right (not_lt.mpr hm)] at he
  have hs := Duplication.twice_degree (-(p.2.1:ℤ))
  have hd : p.2.1 ≤ 2 * Duplication.degree (-(p.2.1:ℤ)) := by
    zify
    nlinarith [sq_nonneg (p.2.1:ℤ)]
  exact ⟨hv.1,by nlinarith⟩

theorem sides {j : ℕ} (hm : 2 ≤ m.val) (hj : j ≤ g) :
    (test B M g m p (j+1) = true → B^(2*j)*(2*p.2.2+1) ≤ 8*M*p.2.1) ∧
    (test B M g m p (j+1) = false → 8*M*p.2.1 ≤ B^(2*j)*(2*p.2.2+1)) := by
  simp only [test,Nat.succ_ne_zero,ite_false,ite_eq_right (by omega : ¬g+1 < j+1),
    Nat.add_sub_cancel,score,ite_eq_right (not_lt.mpr hm),decide_eq_true_eq,decide_eq_false_iff_not]
  zify
  split <;> constructor <;> intro h <;> linarith

theorem tail_first (B g : ℕ) (hm : 2 ≤ m.val) (hp : p ∈ tripleBox M b m)
    (he : tExp m p ≤ M) : test B M g m p 1 = true := by
  obtain ⟨hv,hk⟩ := tail_energy hm hp he
  by_contra! hf
  have hc := (sides (B := B) (j := 0) (M := M) (p := p) hm (Nat.zero_le g)).2
    (Bool.eq_false_iff.mpr hf)
  simp only [mul_zero,pow_zero,one_mul] at hc
  nlinarith [Nat.le_mul_of_pos_left (2*p.2.2+1) hv]

theorem middle {j : ℕ} (hj : j < g) (hm : 2 ≤ m.val) (hp : p ∈ tripleBox M b m)
    (he : tExp m p ≤ M) (hl : test B M g m p (j+1) = true)
    (hr : test B M g m p (j+2) = false) :
    2*p.2.1 ≤ B^(j+1) ∧ B^j*(2*p.2.2+1) ≤ 4*M := by
  obtain ⟨hv,hk⟩ := tail_energy hm hp he
  have hM : 0 < M := by nlinarith
  have h₁ := (sides hm hj.le).1 hl
  have h₂ := (sides hm hj).2 hr
  constructor
  · have hh := (Nat.mul_le_mul_right p.2.1 h₂).trans
      (show _ ≤ B^(2*(j+1))*(2*M) by rw [mul_assoc,mul_comm (2*p.2.2+1)]; exact Nat.mul_le_mul_left _ hk)
    rw [mul_comm 2 (j+1),pow_mul] at hh
    by_contra! hh'
    have hh'' := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hh' (by decide : 2 ≠ 0)) hM
    nlinarith
  · have hh := (Nat.mul_le_mul_right (2*p.2.2+1) h₁).trans
      (show _ ≤ 8*M*(2*M) by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hk)
    rw [mul_comm 2 j,pow_mul] at hh
    nlinarith

theorem descending {j : ℕ} (hB : 0 < B) (hj : j < g)
    (ht : test B M g m p (j+2) = true) : test B M g m p (j+1) = true := by
  have he : (B:ℤ)^(2*j) * (2*(p.2.2:ℤ)+1) ≤ (B:ℤ)^(2*(j+1)) * (2*(p.2.2:ℤ)+1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by omega) (by omega)) (by positivity)
  simp only [test,Nat.succ_ne_zero,ite_false,ite_eq_right (by omega : ¬g+1 < j+2),
    ite_eq_right (by omega : ¬g+1 < j+1),Nat.add_sub_cancel,score,decide_eq_true_eq] at *
  by_cases hm : m.val < 2 <;> simp [hm,show j+2-1 = j+1 by omega] at ht ⊢
  linarith

theorem last (hm : 2 ≤ m.val) (hp : p ∈ tripleBox M b m)
    (he : tExp m p ≤ M) (hl : test B M g m p (g+1) = true) :
    p.2.1^2 ≤ 2*M ∧ B^g*(2*p.2.2+1) ≤ 4*M := by
  obtain ⟨_,hk⟩ := tail_energy hm hp he
  constructor
  · simp only [tExp,ite_eq_right (not_lt.mpr hm)] at he
    have hs := Duplication.twice_degree (-(p.2.1:ℤ))
    zify at he ⊢
    nlinarith
  · have hh := (Nat.mul_le_mul_right (2*p.2.2+1) ((sides hm le_rfl).1 hl)).trans
      (show _ ≤ 8*M*(2*M) by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hk)
    rw [mul_comm 2 g,pow_mul] at hh
    nlinarith

theorem box_split (B M g : ℕ) (t : R) (A : Bases R ι a) (b : Fin k → ℕ)
    (v : Fin h → Word n d → ι → ℤ) (w : Fin k → Word n d → ι → ℤ)
    (Q : Fin a → Word n d → ℤ) (s : Mode k) (Ω : Finset (Word n d)) :
    ∑ p ∈ jointBox M h b s Ω, jointTerm t A b v w Q s p =
      ∑ q : Fin k → Choice g, ∑ p ∈ jointBox M h b s Ω,
        (∏ i, ordinaryTerm t A (v i p.1) (p.2.1 i)) *
        (∏ j, piece B M g (s j) (p.2.2 j) (q j)
          (quotientTerm t A (b j) (w j p.1) (s j) (p.2.2 j))) *
        Joint.external A (fun r => Q r p.1) := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun p _ => split_joint B M g t A b v w Q s p

end ECSolve.FineDigits.Slope
