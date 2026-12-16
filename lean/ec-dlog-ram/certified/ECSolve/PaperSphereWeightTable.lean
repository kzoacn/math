import ECSolve.PaperWindowExecutableCount
import ECSolve.PaperSphereCRTRate

namespace ECSolve.ShortBox.Window
open Finset Lifted FineDigits FineDigits.Signed PaperRate TraceCRT.BinaryPT
variable {q k u e m n : ℕ}

theorem table_num (m e j : ℕ) :
    ((table m e).weight j).num.natAbs ≤ 2^SphereCRT.coeffBits (radix e) m := by
  let l := allLevel (radix e) m
  let i : Fin (cutoff (radix e) m+1) := ⟨min j (cutoff (radix e) m),by omega⟩
  have hd : 0 < (l.D:ℤ) := by exact_mod_cast l.pos
  change ((l.weight i:ℚ) / (l.D:ℚ)).num.natAbs ≤ _
  rw [← Int.cast_natCast,← Rat.divInt_eq_div,Rat.num_divInt]
  refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
  simp only [Int.sign_eq_one_of_pos hd,one_mul]
  exact (le_sup (f:=fun j => (l.weight j).natAbs) (mem_univ i)).trans
    (SphereCRT.coeff_bits ..)

theorem tables_num (T : Tree m n) (hu : 32 ≤ u) (hm : m ≤ 2^u) (he : e ≤ u)
    (i : Fin (count n)) (j : ℕ) :
    ((tables T e i).weight j).num.natAbs ≤ 2^SphereCRT.coeffBits (2^u) (2^u) := by
  induction T generalizing e with
  | point y => simp [tables]; exact Nat.one_le_pow _ _ (by decide)
  | step I J t ih =>
    rw [tables]
    cases i using Fin.cases
    · erw [Fin.cons_zero]
      simp only
      rcases neg_one_pow_eq_or ℚ J.card with h|h <;> rw [h] <;> simp <;>
        exact Nat.one_le_pow _ _ (by decide)
    · rename_i i
      erw [Fin.cons_succ]
      cases i using Fin.cases
      · erw [Fin.cons_zero]
        refine (table_num m e j).trans ?_
        have ha : radix e ≤ 2^u := Nat.pow_le_pow_right (by decide)
          (show rootExp e ≤ u by unfold rootExp; omega)
        have hc : cutoff (radix e) m ≤ cutoff (2^u) (2^u) := by unfold cutoff; gcongr
        unfold SphereCRT.coeffBits WeightBounds.bits
        dsimp only
        gcongr
      · erw [Fin.cons_succ]
        exact ih (by unfold advance rootExp; omega) _

theorem coeffBits_uniform (k : ℕ) : ∃ b, ∀ {q m n e : ℕ}, 1 < q →
    m ≤ k*ceilSqrt q → e ≤ k*ceilSqrt q → ∀ (T : Tree m n) (w : ℕ),
    coeffBits T e w ≤ overhead b q := by
  have h : Low (fun _ q => 2^((k+32)*ceilSqrt q)) :=
    ⟨k+32,fun _ _ _ => by rw [overhead,← pow_mul,mul_comm]⟩
  obtain ⟨b,hb⟩ := (SphereCRT.low_size h h).mul ((SphereCRT.low_cutoff h h).add (Low.const 2))
  refine ⟨b,?_⟩
  intro q m n e hq hm he T w
  let u := (k+32)*ceilSqrt q
  have he' : k*ceilSqrt q ≤ u := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hu : 32 ≤ u := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (small_pos hq))
  apply le_trans _ (hb 0 q hq)
  apply Nat.clog_le_of_le_pow
  refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  cases i using Fin.cases
  · simp [coeffs]; exact Nat.one_le_pow _ _ (by decide)
  · rw [coeffs,Fin.cons_succ]
    exact tables_num T hu ((hm.trans he').trans Nat.lt_two_pow_self.le) (he.trans he') _ j

end ECSolve.ShortBox.Window
