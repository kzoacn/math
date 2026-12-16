import ECSolve.PaperNoShiftFinish
import ECSolve.PaperNodeChoiceRate

namespace ECSolve.NoShift
open Real Filter ECIdentity.Rate SizeRate TraceCRT.BinaryPT Expand Integration PaperRate

variable {B d D k K N A C : ℕ → ℕ} {b a r p s : ℝ}

def budget (D d K N A C : ℕ) :=
  poolWork D (N+2) + orderWork d + NoShift.tableWork d K N A C + 30

/-- The node count and per-node request costs multiply. The triangular
recovery and the input tables fit within this product under these
relative size hypotheses. -/
theorem budget_rate (g : Growth B d b) (hD : ScaleRate D 0)
    (hk : ScaleRate K a) (hn : ScaleRate N r) (hi : ScaleRate A s) (hc : ScaleRate C p)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a ≤ r) (hap : a ≤ p)
    (hs : 0 ≤ s) (hst : s ≤ r+p) :
    ScaleRate (fun n => budget (D n) (d n) (K n) (N n) (A n) (C n)) (r+p) := by
  have hp := ha.trans hap
  have he := g.const_power (F := fun n => 3*d n-1) 2 (by decide) 3 0 (fun _ _ => by omega)
  have hf := g.const_power (F := d) 4 (by decide) 1 0 (fun _ _ => by omega)
  have hz := add_left hn (fixed 2) hr.le
  have hidx := add_left (fixed 6) (mul_left hD (add_left hD (fixed 10) le_rfl)) le_rfl
  have hpool := add_left (add_left (add_right (fixed 2)
    (mul_left hz (add_left hidx (fixed 6) le_rfl)) hr.le)
    (mul_right (fixed 4) hz) le_rfl) (fixed 5) hr.le
  have horr := add_left (add_left (mul_left (fixed 22) he)
    (mul_left (fixed 32) g.dimension) le_rfl) (fixed 12) le_rfl
  have hslot := mul_right g.slots (add_left (mul_right (fixed 7)
    (add_left hk (fixed 2) ha)) (fixed 8) ha)
  have hsample := add_right (add_right (fixed 15) hslot ha)
    (mul_right (mul_left (mul_left (fixed 2) (zero_pow g.dimension 2)) hf)
      (add_left hc (fixed 6) hp)) hap
  have hguard := add_right (add_left (add_right (fixed 2) hslot ha) (fixed 10) ha) hsample hap
  have hd := mul_left (succ_rate hk ha) g.slots
  have hl := add_left hd hk le_rfl
  have hread := add_right (fixed 2) ((succ_rate hl ha).mul (add_left (add_left
    (mul_right (fixed 65) hn) (fixed 15) hr.le) (fixed 6) hr.le)) (by linarith)
  have hw := add_left (add_left (add_left (add_left (add_right (fixed 2)
    (hn.mul (add_left hguard (fixed 6) hp)) (by linarith))
    (mul_right (fixed 8) hn) (by linarith)) hread (by linarith)) hread (by linarith))
    (mul_right (fixed 40) ((add_left hl (fixed 2) ha).pow 2)) (by push_cast; linarith)
  have hrow := add_left (add_right (add_right (fixed 2)
    (mul_right g.slots (add_left hi (fixed 6) hs)) hs) hw hst) (fixed 6) (by linarith)
  have hall := add_left (add_right (NodeChoice.work_rate hn hr) (add_right (fixed 2)
    (mul_right he (add_left (add_left hrow (fixed 4) (by linarith)) (fixed 6)
      (by linarith))) (by linarith)) (by linarith)) (fixed 6) (by linarith)
  unfold budget NoShift.tableWork
  simp only [Columns.indices_length]
  exact add_left (add_right (add_left hpool horr hr.le) hall (by linarith))
    (fixed 30) (by linarith)

def envelope (D d k N A C : ℕ) :=
  Cubic.work (3*d-1) k (budget D d (2*k) N A C) (2^(3*d-1))

theorem envelope_rate (g : Growth B d b) (hD : ScaleRate D 0)
    (hk : ScaleRate k a) (hn : ScaleRate N r) (hi : ScaleRate A s) (hc : ScaleRate C p)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a ≤ r) (hap : a ≤ p)
    (hs : 0 ≤ s) (hst : s ≤ r+p) :
    ScaleRate (fun n => envelope (D n) (d n) (k n) (N n) (A n) (C n))
      (max (r+p) (3*a)) :=
  cubic_rate g hk ha (budget_rate g hD (mul_right (fixed 2) hk) hn hi hc ha hr har hap hs hst)

theorem tuned_envelope_rate (hD : ScaleRate D 0)
    (hi : ScaleRate A (6/√12)) (hc : ScaleRate C (6/√12)) :
    ScaleRate (fun n =>
      let Y := radixY (dimension n) n
      let l := TightDegree.order Y (dimension n)
      envelope (D n) (dimension n) l (count Y (dimension n) (2*l)) (A n) (C n))
      (18/√12) := by
  have g : Growth (fun n => radixY (dimension n) n) dimension (√12)⁻¹ :=
    ⟨by positivity, radix_rate tuning, fun _ => tuning.dim_pos, tuning.dim_over_scale⟩
  have hb : 0 < (√12)⁻¹ := by positivity
  have hprod := (succ_rate g.tight_precision (by positivity)).mul g.tight_degree
  have hn := succ_rate (larger_rate hprod g.tight_precision (by linarith)) (by positivity)
  have hn' : ScaleRate (fun n => Integration.nodes (radixY (dimension n) n) (dimension n)
      (TightDegree.precision (radixY (dimension n) n) (dimension n))) (12*(√12)⁻¹) := by
    unfold Integration.nodes
    simp only [max_comm (TightDegree.precision _ _)]
    exact retag hn (by ring)
  have hz := add_left hn' (mul_left (succ_rate g.tight_precision (by positivity)) g.slots)
    (by linarith)
  rw [div_eq_mul_inv] at hi hc ⊢
  exact retag (envelope_rate g hD g.tight_order hz hi hc (by positivity) (by positivity)
    (by linarith) (by linarith) (by positivity) (by linarith))
    (by rw [max_eq_left (by linarith)]; ring)

end ECSolve.NoShift
