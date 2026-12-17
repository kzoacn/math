import ECSolve.PaperCubicFinish
import ECSolve.PaperRate

namespace ECSolve.PaperRate
open Real Filter ECIdentity.Rate SizeRate TraceCRT.BinaryPT Integration.Downstream

variable {B d k P : ℕ → ℕ} {b a p : ℝ}

theorem cubic_rate (g : Growth B d b) (hk : ScaleRate k a) (ha : 0 ≤ a)
    (hp : ScaleRate P p) :
    ScaleRate (fun n => Cubic.work (3*d n-1) (k n) (P n) (2^(3*d n-1)))
      (max p (3*a)) := by
  have h := g.col
  have he := g.const_power (F := fun n => 3*d n-1) 2 (by decide) 3 0 (fun _ _ => by omega)
  have hs := zero_pow (succ_rate h le_rfl) 2
  have hd : ScaleRate (fun n => destWork (3*d n-1)) 0 :=
    add_left (add_left (fixed 3) (mul_left h (fixed 8)) le_rfl)
      (add_left (mul_left (fixed 24) hs) (fixed 12) le_rfl) le_rfl
  have ht := succ_rate (mul_right (fixed 2) hk) ha
  have hz := mul_right (fixed 1536) (retag (ht.pow 2) (show (2:ℕ) * a = 2*a by norm_num))
  have hc : ScaleRate (fun n => cellWork (3*d n-1) (k n)) (2*a) := by
    have h₁ := mul_right h (add_left (add_right (fixed 1) hz (by positivity)) (fixed 7)
      (by positivity))
    exact add_left (add_left (add_left (add_left (add_right
      (add_left hd (fixed 3) le_rfl) h₁ (by positivity)) (fixed 3) (by positivity))
      hz le_rfl) (add_left (mul_right (fixed 4) (mul_right (fixed 2) hk)) (fixed 3) ha)
      (by linarith)) (fixed 4) (by positivity)
  have hr := add_right (fixed 1) (mul_right he ht) ha
  have hn := mul_right (fixed 2) (mul_left (succ_rate hk ha) he)
  have hu := succ_rate hn ha
  have hv := succ_rate hr ha

  have hm := mul_right he hn
  have hw := add_right (fixed 2) (hm.mul (add_left (add_left hc (fixed 3)
    (by positivity)) (fixed 6) (by positivity))) (by positivity)
  have hu₂ := succ_rate hu ha
  have hrow := (add_left hr (fixed 2) ha).mul ((mul_right (fixed 64) hu₂).mul hu₂)
  have ho := add_right (fixed 3) (mul_left (mul_left (succ_rate hk ha) he)
    (add_left hd (fixed 10) le_rfl)) ha
  have h₁ := mul_left (mul_left (mul_left (succ_rate hm ha) (succ_rate he le_rfl))
    (fixed 32)) hs
  have h₂ := add_left (add_left (add_left (add_left
    (mul_left (mul_left (succ_rate hm ha) (fixed 32)) hs)
    (mul_right (fixed 8) hk) le_rfl) (fixed 3) ha) hd ha) (fixed 16) ha
  have hacc := add_right h₁ ((hv.mul hu).mul h₂) (by linarith)
  refine retag (add_left (add_left (add_left (hp.add hw) hrow ?_) ho ?_) hacc ?_) ?_
  all_goals first
    | apply le_max_of_le_right; linarith
    | congr 1; ring

/-- Quartic precision is compatible with the target for the new solver,
provided the input table can be prepared within the same rate. -/
theorem cubic_target (hp : ScaleRate P (√12)) :
    ScaleRate (fun n =>
      let m := 3*dimension n-1
      let l := TightDegree.order (radixY (dimension n) n) (dimension n)
      Cubic.work m l (P n) (2^m)) (√12) := by
  have g : Growth (fun n => radixY (dimension n) n) dimension (√12)⁻¹ :=
    ⟨by positivity, radix_rate tuning, fun _ => tuning.dim_pos, tuning.dim_over_scale⟩
  apply retag (cubic_rate g g.tight_order (by positivity) hp)
  rw [← mul_assoc,← div_eq_mul_inv,show (3:ℝ)*4 = 12 by norm_num]
  apply max_eq_left
  rw [div_le_iff₀ (by positivity),← sq,sq_sqrt (by norm_num)]

end ECSolve.PaperRate
