import ECSolve.PaperNodeChoiceFinish
import ECSolve.PaperCubicRate
import ECSolve.PaperFinishRateTotal

namespace ECSolve.NodeChoice
open Real Filter ECIdentity.Rate SizeRate TraceCRT.BinaryPT Expand Integration PaperRate

variable {B d D K N A C : ℕ → ℕ} {b : ℝ}

theorem prepared_rate (g : Growth B d b) (hb : 0 < b) (hD : ScaleRate D 0)
    (hk : ScaleRate K (4*b)) (hn : ScaleRate N (12*b))
    (ha : ScaleRate A (6*b)) (hc : ScaleRate C (6*b)) :
    ScaleRate (fun n => poolWork (D n) (shiftLimit (d n) (K n) (N n)) + orderWork (d n) +
      NodeChoice.tableWork (d n) (K n) (N n) (shiftLimit (d n) (K n) (N n)) (A n) (C n) + 30) (32*b) := by
  have he := g.const_power (F := fun n => 3*d n-1) 2 (by decide) 3 0 (fun _ _ => by omega)
  have hf := g.const_power (F := d) 4 (by decide) 1 0 (fun _ _ => by omega)
  have hs := succ_rate hk (by positivity)
  have hshift := add_left (hn.mul (mul_left hs g.slots)) (fixed 2) (by positivity)
  have hi := add_left (fixed 6) (mul_left hD (add_left hD (fixed 10) le_rfl)) le_rfl
  have hpool := add_left (add_left (add_right (fixed 2)
    (mul_left hshift (add_left hi (fixed 6) le_rfl)) (by positivity))
    (mul_right (fixed 4) hshift) le_rfl) (fixed 5) (by positivity)
  have horr := add_left (add_left (mul_left (fixed 22) he)
    (mul_left (fixed 32) g.dimension) le_rfl) (fixed 12) le_rfl
  have hslot := mul_right g.slots (add_left (mul_right (fixed 7)
    (add_left hk (fixed 2) (by positivity))) (fixed 8) (by positivity))
  have hsample := add_right (add_right (fixed 15) hslot (by positivity))
    (mul_right (mul_left (mul_left (fixed 2) (zero_pow g.dimension 2)) hf)
      (add_left hc (fixed 6) (by positivity))) (by linarith)
  have hcache := add_left (add_left (add_left (add_left (add_right (fixed 2)
    (hn.mul (add_left hsample (fixed 6) (by positivity))) (by positivity))
    (mul_right (fixed 8) hn) (by linarith))
    (add_right (fixed 2) (hs.mul (add_left (add_left (mul_right (fixed 64) hn)
      (fixed 20) (by positivity)) (fixed 6) (by positivity))) (by positivity)) (by linarith))
    (mul_right (fixed 4) hs) (by linarith)) (fixed 10) (by positivity)
  have hcand := add_left (add_left (add_left (add_right (fixed 2)
    (hn.mul (add_left (add_left (add_right (fixed 2) hslot (by positivity))
      (fixed 8) (by positivity)) (fixed 6) (by positivity))) (by positivity))
      (mul_right (fixed 4) hn) (by linarith)) (fixed 6) (by positivity)) (fixed 6) (by positivity)
  have htest := add_right (fixed 2) (hshift.mul hcand) (by positivity)
  have hrow := add_left (add_left (add_right (add_right (fixed 2)
    (mul_right g.slots (add_left ha (fixed 6) (by positivity))) (by positivity))
    htest (by linarith)) hcache (by linarith)) (fixed 9) (by positivity)
  have hgen := work_rate hn (by positivity)
  have hall := add_left (add_right hgen (add_right (fixed 2)
    (mul_right he (add_left (add_left hrow (fixed 4) (by positivity)) (fixed 6)
      (by positivity))) (by positivity)) (by linarith)) (fixed 6) (by positivity)
  unfold NodeChoice.tableWork
  simp only [Columns.indices_length]
  exact retag (add_left (add_right (add_left hpool horr (by positivity)) hall
    (by linarith)) (fixed 30) (by positivity)) (by ring)

def envelope (D B d k A C : ℕ) :=
  Cubic.work (3*d-1) k (totalWork D B d (2*k) A C) (2^(3*d-1))

theorem envelope_rate_exact (g : Growth B d b) (hb : 0 < b) (hD : ScaleRate D 0)
    (ha : ScaleRate A (6*b)) (hc : ScaleRate C (6*b)) :
    ScaleRate (fun n => envelope (D n) (B n) (d n)
      (TightDegree.order (B n) (d n)) (A n) (C n)) (32*b) := by
  have hprod := (succ_rate g.tight_precision (by positivity)).mul g.tight_degree
  have hn := succ_rate (larger_rate hprod g.tight_precision (by linarith)) (by positivity)
  have hnodes : ScaleRate (fun n => Integration.nodes (B n) (d n)
      (TightDegree.precision (B n) (d n))) (12*b) := by
    unfold Integration.nodes
    simp only [max_comm (TightDegree.precision _ _)]
    exact retag hn (by ring)
  have hp := prepared_rate g hb hD g.tight_precision hnodes ha hc
  exact retag (cubic_rate g g.tight_order (by positivity) hp) (max_eq_left (by linarith))

theorem tuned_envelope_rate (hD : ScaleRate D 0)
    (ha : ScaleRate A (6/√12)) (hc : ScaleRate C (6/√12)) :
    ScaleRate (fun n =>
      let Y := radixY (dimension n) n
      envelope (D n) Y (dimension n) (TightDegree.order Y (dimension n))
        (A n) (C n)) (32/√12) := by
  have g : Growth (fun n => radixY (dimension n) n) dimension (√12)⁻¹ :=
    ⟨by positivity, radix_rate tuning, fun _ => tuning.dim_pos, tuning.dim_over_scale⟩
  apply retag (envelope_rate_exact g (by positivity) hD
    (retag ha (div_eq_mul_inv _ _)) (retag hc (div_eq_mul_inv _ _)))
  rw [div_eq_mul_inv]

end ECSolve.NodeChoice
