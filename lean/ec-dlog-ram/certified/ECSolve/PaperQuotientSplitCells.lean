import ECSolve.PaperQuotientSplitCancel

namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Finset
variable {R : Type*} [CommRing R] {M B g b D : ℕ} {t : R}

abbrev Choice (g : ℕ) := Option (Fin (g+1))

def domain (M b : ℕ) : Choice g → Finset (ℤ × ℤ)
  | none => ((range (M+1)).image fun j : ℕ => -2*(j:ℤ)-1) ×ˢ wide b M
  | some _ => Icc (-(M:ℤ)) (M:ℤ) ×ˢ Icc (-(M:ℤ)-1) (M:ℤ)

def cell (B M : ℕ) (t : R) (z : Rˣ) (b : ℕ) (expand : Prop) [Decidable expand]
    (q : Choice g) (p : ℤ × ℤ) : R :=
  match q with
  | none => if expand then full t z b p.1 p.2 else unpaired t z b p.1 p.2
  | some j => band B M g j p.1 p.2 (mono t z p.1 p.2)

def depth : Choice g → Bool → ℕ
  | none, false => g
  | none, true => 2*g
  | some j, false => j.val
  | some j, true => 2*g-j.val

def margin (B D : ℕ) := 2*Slope.slack 1 D+1+Slope.slack B D

theorem cell_support (ht : t^(M+1) = 0) (z : Rˣ) (hB : 0 < B)
    (_hb : 0 < b) (hy : b ≤ B^g) (hc : M ≤ D*(B^g)^2)
    (q : Choice g) (p : ℤ × ℤ) (hn : cell B M t z b False q p ≠ 0) :
    p ∈ domain M b q ∧ p.1.natAbs ≤ B^(depth q false)*margin B D ∧
      p.2.natAbs ≤ B^(depth q true)*margin B D := by
  rcases p with ⟨L,w⟩
  cases q with
  | some j =>
    have hj : j.val ≤ g := by omega
    simp only [cell] at hn
    have h := bounds ht hB hj hn hc
    simp only [domain,mem_product,depth]
    exact ⟨signed_support ht z hB hj hn, h.1.trans (Nat.mul_le_mul_left _ (by unfold margin; omega)),
      h.2.trans (Nat.mul_le_mul_left _ (by unfold margin; omega))⟩
  | none =>
    simp only [cell,ite_false] at hn
    have h := unpaired_support ht (by positivity) hy hc hn
    simp only [domain,mem_product,depth,show 2*g = g*2 by omega,pow_mul]
    refine ⟨?_, h.1.trans (Nat.mul_le_mul_left _ (by unfold margin; omega)),
      h.2.trans (Nat.mul_le_mul_left _ (by unfold margin; omega))⟩
    unfold unpaired geomPiece at hn
    split at hn
    next h₀ =>
      split at hn
      next h₁ =>
        have h₂ : halfIndex L ≤ 0 := by
          by_contra! hh
          nlinarith [h₀.2, show (1:ℤ) ≤ halfIndex L by omega]
        have h₃ : -(M:ℤ) ≤ halfIndex L := by
          by_contra! hh
          exact hn (by rw [B_outside ht _ (.inl hh),zero_mul])
        refine ⟨mem_image.mpr ⟨(-halfIndex L).toNat,mem_range.mpr (by omega),?_⟩,?_⟩
        · unfold halfIndex at *
          omega
        · rw [wide,mem_Ico]
          constructor <;> nlinarith [h₀.2]
      · contradiction
    · contradiction

theorem geom_cell (t : R) (z : Rˣ) (hb : 0 < b) (M B g : ℕ) :
    ∑ p ∈ domain M b (none : Choice g), cell B M t z b False (none : Choice g) p =
      geomTheta M t z b := by
  rw [domain,sum_product,sum_image (by intro i _ j _ h; dsimp at h; omega),geomTheta]
  refine sum_congr rfl fun j hj => ?_
  have he : halfIndex (-2*(j:ℤ)-1) = -j := by unfold halfIndex; omega
  simp only [cell,ite_false,unpaired,geomPiece,he,show (-2*(j:ℤ)-1)%2 = 1 by omega,
    true_and,B_neg,← ite_and,mul_neg,sub_neg_eq_add]
  rw [← sum_filter,block_Ico z hb,mul_sum]
  congr 1
  ext w
  simp only [mem_filter,wide,mem_Ico]
  have h : (j:ℤ) ≤ M := by rw [mem_range] at hj; omega
  constructor
  · intro hh
    constructor <;> linarith [hh.2.1,hh.2.2]
  intro hh
  exact ⟨⟨by nlinarith [hh.1],by nlinarith [hh.2]⟩, by constructor <;> linarith [hh.1,hh.2]⟩

end ECSolve.FineDigits.Signed
