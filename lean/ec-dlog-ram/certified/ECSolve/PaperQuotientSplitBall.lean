import ECSolve.PaperQuotientSplitWide
import ECSolve.PaperDigitTop

namespace ECSolve.FineDigits.Slope
open ECIdentity Joint Finset Duplication ShortBox.Lifted
variable {B M g b : ℕ} {m : Fin 4} {p : Triple}

def slack (B D : ℕ) := B + 4*D + 2

theorem short_degree {l : ℤ} {D : ℕ} (hB : 0 < B) (he : degree l ≤ M)
    (hc : M ≤ D*(B^g)^2) :
    l.natAbs ≤ B^g * slack B D := by
  have hl : l.natAbs^2 ≤ 4*M+1 := by
    rw [← Int.natAbs_pow,← Int.ofNat_le,Int.natAbs_of_nonneg (sq_nonneg _)]
    have hh := twice_degree l
    zify at he
    push_cast
    nlinarith [sq_nonneg (l-1)]
  by_contra! h
  have hs := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  rw [mul_pow] at hs
  have hd : 4*D+1 ≤ (slack B D)^2 := by unfold slack; nlinarith
  have hz : 1 ≤ (B^g)^2 := Nat.pow_pos (Nat.pow_pos hB)
  nlinarith [Nat.mul_le_mul_left ((B^g)^2) hd]

def lowDepth (g : ℕ) (m : Fin 4) (i : Fin (g+2)) :=
  if m.val < 2 then g else i.val - 1

theorem levels {D : ℕ} (hB : 0 < B) (hc : M ≤ D*(B^g)^2) (hb : b ≤ B^g)
    (hp : p ∈ tripleBox M b m) (he : tExp m p ≤ M)
    (i : Fin (g+2)) (hd : test B M g m p i ≠ test B M g m p (i.val+1)) :
    p.1.natAbs ≤ B^g * slack B D ∧
    p.2.1 ≤ B^lowDepth g m i * slack B D ∧
    p.2.2 ≤ B^(2*g-lowDepth g m i) * slack B D := by
  have hm : lowDepth g m i ≤ g := by unfold lowDepth; split <;> omega
  have hp' := hp
  simp only [tripleBox,firstInterval,secondInterval,thirdInterval,mem_product] at hp'
  by_cases h : m.val < 2
  · simp only [h,ite_true,mem_Icc,mem_range] at hp'
    simp only [tExp,h,ite_true] at he
    have ht := short_degree hB he hc
    simp only [lowDepth,h,ite_true,show 2*g-g = g by omega]
    have hh : 1 ≤ slack B D := by unfold slack; omega
    have hh' := Nat.le_mul_of_pos_right (B^g) hh
    unfold jIndex at ht
    omega
  have h' : 2 ≤ m.val := by omega
  have ha : degree p.1 ≤ M := by simp only [tExp,h,ite_false] at he; omega
  refine ⟨short_degree hB ha hc,?_,?_⟩
  · rcases tail_support B M g hB h' hp he i hd with ⟨j,hj,hi,hν,_⟩ | ⟨hi,hν,_⟩
    · rw [lowDepth,ite_eq_right h,hi,Nat.add_sub_cancel]
      rw [pow_succ] at hν
      exact (by omega : p.2.1 ≤ B^j*B).trans (Nat.mul_le_mul_left _ (by unfold slack; omega))
    · rw [lowDepth,ite_eq_right h,hi,Nat.add_sub_cancel]
      by_contra! hf
      have hs := Nat.pow_lt_pow_left hf (by decide : 2 ≠ 0)
      rw [mul_pow] at hs
      have hD : 2*D ≤ slack B D ^ 2 := by unfold slack; nlinarith
      nlinarith [Nat.mul_le_mul_left ((B^g)^2) hD]
  · have hk : B^lowDepth g m i * (2*p.2.2+1) ≤ 4*M := by
      rcases tail_support B M g hB h' hp he i hd with ⟨j,_,hi,_,hk⟩ | ⟨hi,_,hk⟩ <;>
        simpa [lowDepth,h,hi] using hk
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hB : 0 < B^lowDepth g m i)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),mul_comm 2 g,pow_mul]
    have hh : 4*D ≤ slack B D := by unfold slack; omega
    nlinarith [Nat.mul_le_mul_left ((B^g)^2) hh]

variable {h k n d A H D : ℕ} {mult : Fin k → ℕ} {s : Mode k} {Ω : Finset (Digits.Word n d)}

abbrev Axis (h k : ℕ) := Fin h ⊕ (Fin k × Fin 3)

def coordinate (p : Point n d h k) : Axis h k → ℤ
  | .inl i => p.2.1 i
  | .inr (j,i) => ![(p.2.2 j).1,((p.2.2 j).2.1:ℤ),((p.2.2 j).2.2:ℤ)] i

def depths (s : Mode k) (u : Fin k → Fin (g+2)) : Axis h k → ℕ
  | .inl _ => g
  | .inr (j,i) => ![g,lowDepth g (s j) (u j),2*g-lowDepth g (s j) (u j)] i

theorem active_bound (hB : 0 < B) (hc : M ≤ D*(B^g)^2) (hb : ∀ j, mult j ≤ B^g)
    {u : Fin k → Fin (g+2)} {x : Point n d h k} (hp : x ∈ jointBox M h mult s Ω)
    (hx : active B M g s u x) (i : Axis h k) :
    (coordinate x i).natAbs ≤ B^depths s u i * slack B D := by
  rcases i with i | ⟨j,i⟩
  · exact short_degree hB (hx.1 i) hc
  · simp only [jointBox,extras,mem_product,Fintype.mem_piFinset] at hp
    have ht := levels hB hc (hb j) (hp.2.2 j) (hx.2 j).1 (u j) (hx.2 j).2
    fin_cases i
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2

theorem active_ball (ha : 0 < A) (hc : M ≤ D*((A^2+1)^g)^2)
    (hb : ∀ j, mult j ≤ (A^2+1)^g)
    {u : Fin k → Fin (g+2)} {x : Point n d h k} (hp : x ∈ jointBox M h mult s Ω)
    (hx : active (A^2+1) M g s u x) {z : Axis h k → ℤ}
    (hz : ∀ i, Chain A H (depths s u i) (coordinate x i) (z i)) :
    ∑ i, (z i)^2 ≤ ((h+3*k : ℕ):ℤ) * ((slack (A^2+1) D + carry A H : ℕ):ℤ)^2 := by
  have hq (i) := active_bound (by positivity) hc hb hp hx i
  apply (top_ball ha hz hq).trans
  have he (i : Axis h k) : (A^2+1)^depths s u i * slack (A^2+1) D /
      (A^2+1)^depths s u i = slack (A^2+1) D :=
    Nat.mul_div_cancel_left _ (by positivity)
  simp [topRadius,he,Axis,mul_comm]

theorem shell_widen {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]
    {t : R} (ht : t^(M+1) = 0) {a : ℕ} (bases : Bases R ι a)
    (v : Fin h → Digits.Word n d → ι → ℤ) (w : Fin k → Digits.Word n d → ι → ℤ)
    (Q : Fin a → Digits.Word n d → ℤ) (ha : 0 < A) (hc : M ≤ D*((A^2+1)^g)^2)
    (hb : ∀ j, mult j ≤ (A^2+1)^g)
    (S : (Fin k → Fin (g+2)) → Finset (Point n d h k))
    (had : ∀ u, ∀ x ∈ S u, allowed mult s Ω x)
    (top : (Fin k → Fin (g+2)) → Point n d h k → Axis h k → ℤ)
    (hz : ∀ u, ∀ x ∈ jointBox M h mult s Ω, ∀ i,
      Chain A H (depths s u i) (coordinate x i) (top u x i))
    (hs : ∀ u, ∀ x ∈ jointBox M h mult s Ω,
      ∑ i, (top u x i)^2 ≤ ((h+3*k : ℕ):ℤ) * ((slack (A^2+1) D + carry A H : ℕ):ℤ)^2 →
        x ∈ S u) :
    ∑ x ∈ jointBox M h mult s Ω, jointTerm t bases mult v w Q s x =
      ∑ u : Fin k → Fin (g+2), ∑ x ∈ S u, part (A^2+1) M g bases mult v w Q s t u x :=
  widening _ _ _ _ _ _ _ _ _ _ ht S had fun u x hp hx =>
    hs u x hp (active_ball ha hc hb hp hx (hz u x hp))

end ECSolve.FineDigits.Slope
