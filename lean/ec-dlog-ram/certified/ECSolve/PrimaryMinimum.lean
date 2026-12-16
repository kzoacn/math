import ECSolve.PrimarySize

/-!
# Minimum legal input length and unique decoding

The chosen tree representation uses two bits per width unit. A modulus
contains at least two residues, one nonzero. At least one of the five
Weierstrass coefficients is nonzero on a smooth curve. Both minima are
attained over the two-element field with the polynomial X.
-/

namespace ECSolve.Primary

open ECSolve.TraceCRT BinaryPT WeierstrassCurve BinaryTwo.Synthetic Polynomial

namespace Presentation

private theorem list_lower {p : ℕ} (xs : List (ZMod p)) :
    2 * xs.length + 1 ≤ (encode xs).width := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [width_encode_cons,width_encode_zmod,List.length_cons]
    omega

private theorem nonzero_lower {p : ℕ} [NeZero p] (xs : List (ZMod p))
    (h : ∃ x ∈ xs, x ≠ 0) : 2 * xs.length + 2 ≤ (encode xs).width := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [width_encode_cons,width_encode_zmod,List.length_cons]
    obtain ⟨y,hy,hne⟩ := h
    rcases List.mem_cons.mp hy with rfl | hmem
    · have := Nat.size_pos.mpr (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hne))
      have := list_lower xs
      omega
    have := ih ⟨y,hmem,hne⟩
    omega

private theorem poly_zero {p : ℕ} [Fact p.Prime] (xs : List (ZMod p))
    (h : ∀ x ∈ xs, x = 0) : poly xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [poly,h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp

variable (B : Presentation)

theorem width_ge : 10 ≤ (encode B).width := by
  have h : ∃ x ∈ B.modulus.cs, x ≠ 0 := by
    by_contra! hn
    exact B.modulus.monic.ne_zero (poly_zero _ hn)
  have hw := nonzero_lower _ h
  rw [B.modulus.length] at hw
  have hdeg := B.degree_pos
  have hp : 1 < B.p.size := Nat.lt_size.mpr B.prime_p.two_le
  rw [B.encode_eq,width_encode_prod]
  dsimp only
  rw [width_encode_nat]
  omega

theorem vector_width_ge (x : B.K) : 3 ≤ (encode x).width := by
  have h := list_lower (List.ofFn x.coeffs)
  rw [List.length_ofFn] at h
  exact le_trans (by have := B.degree_pos;omega) h

theorem vector_width_nonzero (x : B.K) (hx : x ≠ 0) : 4 ≤ (encode x).width := by
  have h : ∃ z ∈ List.ofFn x.coeffs, z ≠ 0 := by
    by_contra! hn
    apply hx
    apply BinaryCircle.VectorField.E.ext
    intro i
    rw [hn _ (List.mem_ofFn.mpr ⟨i,rfl⟩)]
    exact (BinaryCircle.VectorField.coeffs_ofFn _ (fun _ => (0:ZMod B.p)) i).symm
  have hw := nonzero_lower _ h
  rw [List.length_ofFn] at hw
  exact le_trans (by have := B.degree_pos;omega) hw

theorem curve_width_ge (W : Affine B.K) (hd : W.Δ ≠ 0) : 20 ≤ (encode W).width := by
  have h : W.a₁ ≠ 0 ∨ W.a₂ ≠ 0 ∨ W.a₃ ≠ 0 ∨ W.a₄ ≠ 0 ∨ W.a₆ ≠ 0 := by
    by_contra! he
    apply hd
    simp [Δ,b₂,b₄,b₆,b₈,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2]
  rw [Normalize.Bits.encode_curve]
  simp only [width_encode_prod]
  have := B.vector_width_ge W.a₁
  have := B.vector_width_ge W.a₂
  have := B.vector_width_ge W.a₃
  have := B.vector_width_ge W.a₄
  have := B.vector_width_ge W.a₆
  rcases h with h | h | h | h | h <;> have := B.vector_width_nonzero _ h <;> omega

/-- The polynomial X gives the ordinary prime field in the same format. -/
def linear (p : ℕ) [Fact p.Prime] : Presentation :=
  { p := p, degree := 1, modulus := {
    cs := [0,1]
    monic := by simp [poly]
    irreducible := by simpa [poly] using (irreducible_X (R := ZMod p))
    degree := by simp [poly]
    length := rfl
  } }

end Presentation

namespace CurveInput

theorem bits_ge (D : CurveInput) : 70 ≤ D.word.bits.length := by
  have hw := D.presentation.curve_width_ge D.W D.smooth
  have hf := D.presentation.width_ge
  have h (R : D.W.Point) : 1 ≤ (encode R).width := by
    cases R with
    | zero => exact le_rfl
    | some _ _ _ => exact Nat.succ_pos _
  have := h D.P
  have := h D.Q
  rw [Tree.bits_length,word,encode_eq]
  simp only [width_encode_prod]
  omega

theorem read_word (D : CurveInput) : Tree.readBits D.word.bits = [encode D] :=
  Tree.readBits_single _

theorem unique_word {D E : CurveInput} {u v : List Bool}
    (h : D.word.bits ++ u = E.word.bits ++ v) : D = E ∧ u = v :=
  ⟨encode_injective (Tree.bits_unique h).1,(Tree.bits_unique h).2⟩

def shortest : CurveInput :=
  let B := Presentation.linear 2
  let W : Affine B.K := ⟨0,0,1,0,0⟩
  ⟨B,W,by rw [Δ_of_char_two];simp [W],0,0⟩

theorem shortest_bits : shortest.word.bits.length = 70 := by decide

theorem minimum_bits : IsLeast (Set.range (fun D : CurveInput => D.word.bits.length)) 70 := by
  refine ⟨⟨shortest,shortest_bits⟩,?_⟩
  rintro _ ⟨D,rfl⟩
  exact D.bits_ge

end CurveInput

#print axioms CurveInput.minimum_bits
#print axioms CurveInput.unique_word

end ECSolve.Primary
