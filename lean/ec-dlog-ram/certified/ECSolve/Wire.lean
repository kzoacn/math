import ECSolve.Specification
import ECSolve.PrimaryMinimum
import ECSolve.TraceCRTRelabel

/-!
# Agreement of the independent bit specification with the compiled codes
-/

namespace ECSolve.Specification
open Primary TraceCRT.BinaryPT WeierstrassCurve Turing

theorem number_eq (n : ℕ) : number n = (encode n).bits := by
  change digits n.bits = Tree.digits n.bits
  induction n.bits with
  | nil => rfl
  | cons a s ih => rw [digits,Tree.digits,ih]

theorem pair_eq (x y : Tree) : pair x.bits y.bits = (Tree.pair x y).bits := rfl

theorem residues_eq {p : ℕ} (l : List (ZMod p)) : residues l = (encode l).bits := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [residues,number_eq,ih]
    rfl

theorem element_eq (F : Presentation) (x : F.K) : element F x = (encode x).bits :=
  residues_eq _

theorem point_eq (F : Presentation) {W : Affine F.K} (R : W.Point) :
    point F R = (encode R).bits := by
  cases R with
  | zero => rfl
  | some x y h =>
    rw [point,element_eq,element_eq]
    rfl

theorem input_eq (D : CurveInput) : input D = D.word.bits := by
  simp only [input,number_eq,residues_eq,element_eq,point_eq,pair_eq]
  rfl

theorem output_eq (z : Option ℕ) : output z = (encode z).bits := by
  cases z with
  | none => rfl
  | some n =>
    rw [output,number_eq]
    rfl

theorem pair_output_eq (z : ℕ × Option ℕ) :
    pair (number z.1) (output z.2) = (encode z).bits := by
  rw [number_eq,output_eq]
  rfl

theorem input_length (D : CurveInput) : 70 ≤ (input D).length ∧
    (input D).length ≤ 84*D.q.size+46 ∧ D.q.size ≤ ((input D).length / 2)^2 + 1 := by
  rw [input_eq]
  refine ⟨D.bits_ge,D.bits_le,?_⟩
  rw [Tree.bits_length,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact D.size_q_le

theorem input_unique {D F : CurveInput} {v w : Bits} (h : input D ++ v = input F ++ w) :
    D = F ∧ v = w := by
  rw [input_eq,input_eq] at h
  exact CurveInput.unique_word h

theorem output_unique {i j : Option ℕ} {v w : Bits} (h : output i ++ v = output j ++ w) :
    i = j ∧ v = w := by
  rw [output_eq,output_eq] at h
  exact ⟨encode_injective (Tree.bits_unique h).1, (Tree.bits_unique h).2⟩

theorem read_tape {a s : ℕ} {M : TM0.Machine (Fin (a+3)) (Fin (s+1))} {t : ℕ}
    {D : CurveInput} {z : Option ℕ}
    (h : TapeWithin M D.word.bits (encode z).bits t) :
    halts M (input D) (output z) t := by
  rw [input_eq,output_eq]
  exact h

theorem read_both {a s : ℕ} {M : TM0.Machine (Fin (a+3)) (Fin (s+1))} {t : ℕ}
    {D : CurveInput} {z : ℕ × Option ℕ}
    (h : TapeWithin M D.word.bits (encode z).bits t) :
    halts M (input D) (pair (number z.1) (output z.2)) t := by
  rw [input_eq,pair_output_eq]
  exact h

end ECSolve.Specification
