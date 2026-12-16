import ECSolve.PaperSelect
import ECSolve.PaperFiniteDecode

namespace ECSolve.ShortBox.Compressed
open Elimination ECSolve.ShortBox.Theta Finset

/-- Compute the integer normalization before reducing in the input field. -/
def level (A n : ℕ) : Lifted.Level A (n+1) := by
  let c := (eliminate (List.finRange _) (Selection.system A (cutoff A (n+1)) n)).2
  let D := ∏ j, (c j).den
  let a := fun j => D / (c j).den
  let w := fun j => (c j).num * (a j:ℤ)
  have he (j) : (w j:ℚ) = D * c j := by
    have hd : (c j).den ∣ D := dvd_prod_of_mem _ (mem_univ j)
    have ha : (c j).den * a j = D := Nat.mul_div_cancel' hd
    unfold w
    rw [Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num]
    calc
      _ = ((↑((c j).den * a j) : ℚ) * c j) := by push_cast; ring
      _ = _ := by rw [ha]
  refine ⟨D,prod_pos (fun _ _ => Rat.den_pos _),w,fun z => ?_⟩
  apply (Int.cast_injective (α := ℚ))
  push_cast
  simp_rw [he,mul_assoc]
  rw [← mul_sum]
  change (D:ℚ) * (∑ j, Selection.weights A n j * coeff A z j) = _
  rw [Selection.weights_correct,mul_one]

def step {X : Type} {A n : ℕ} (target : X → Vec (n+1))
    (next : X → Vec (n+1) → X) (tail : Lifted.Plan A X) : Lifted.Plan A X :=
  .step (level A n) target next tail

-- Example 5.2 admits a solution supported on shells zero and two.
#guard (let l := level 2 1
        l.D == 1 && (List.ofFn l.weight).zipIdx.filter (fun i => i.1 != 0) == [(1,0),(1,2)])

end ECSolve.ShortBox.Compressed
