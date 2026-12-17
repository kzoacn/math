import ECSolve.PaperDownstreamBounds
import ECSolve.PaperCounts

/-! Rates for the current counted reconstruction. The cubic scan allowance
is a property of this envelope, not a lower bound on execution time. -/
namespace ECSolve.PaperRate
open Real Filter ECIdentity.Rate SizeRate TraceCRT.BinaryPT Expand Integration
open Integration.Downstream

theorem scan_cube (D B d K A C : ℕ) :
    edgeNodes B d K ^ 3 ≤ totalWork D B d K A C := by
  have hn : edgeNodes B d K ≤ Integration.nodes B d K :=
    Nat.succ_le_succ (le_max_right _ _)
  have ht := Nat.pow_le_pow_left hn 3
  apply ht.trans
  rw [pow_succ]
  have hu := Nat.mul_le_mul (Nat.le_add_right ((Integration.nodes B d K)^2) 2)
    (show Integration.nodes B d K ≤ 8+15*Integration.nodes B d K+6 by omega)
  unfold totalWork shortWork
  dsimp only
  omega

def finishEnvelope (D B d k A C : ℕ) :=
  finishWork (3*d-1) k (totalWork D B d (2*k) A C)
    (2^(3*d-1)) (cellWork (3*d-1) k) (outputWork (3*d-1) k)

theorem scan_le_finish (D B d k A C : ℕ) :
    edgeNodes B d (2*k)^3 ≤ finishEnvelope D B d k A C := by
  apply (scan_cube D B d (2*k) A C).trans
  unfold finishEnvelope finishWork
  dsimp only
  exact (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

theorem finish_exceeds {time : ℕ → ℕ} (ht : Specification.rate time (√12)) :
    ∀ᶠ q in atTop, ∀ D A C : ℕ,
      let n := bitSpan q
      let B := radixY (dimension n) n
      time q < finishEnvelope D B (dimension n) (TightDegree.order B (dimension n)) A C := by
  filter_upwards [cube_exceeds ht] with q hq
  exact fun D A C => hq.trans_le (scan_le_finish _ _ _ _ _ _)

variable {B d k P : ℕ → ℕ} {b a p : ℝ}

/-- The charged final solve has exact rate max(p,4a) when precision has
rate a and all preparation combined has rate p. -/
theorem finish_rate (g : Growth B d b) (hk : ScaleRate k a) (ha : 0 ≤ a)
    (hp : ScaleRate P p) :
    ScaleRate (fun n => finishWork (3*d n-1) (k n) (P n) (2^(3*d n-1))
      (cellWork (3*d n-1) (k n)) (outputWork (3*d n-1) (k n))) (max p (4*a)) := by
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
  have hm : ScaleRate (fun n => max 3 (cellWork (3*d n-1) (k n))) (2*a) := by
    have eq (n : ℕ) : max 3 (cellWork (3*d n-1) (k n)) = cellWork (3*d n-1) (k n) :=
      max_eq_right (by unfold cellWork; omega)
    simp only [eq]
    exact hc
  have hr := add_right (fixed 1) (mul_right he ht) ha
  have hn := mul_right (fixed 2) (mul_left (succ_rate hk ha) he)
  have hu := succ_rate hn ha
  have hv := succ_rate hr ha
  have hmat := add_right (fixed 2) (hr.mul (add_left (add_left
    (add_right (fixed 2) (hu.mul (add_left (add_left hm (fixed 3) (by positivity))
      (fixed 6) (by positivity))) (by positivity)) (fixed 3) (by positivity))
      (fixed 6) (by positivity))) (by positivity)
  have htar := mul_right (fixed 100) ((succ_rate hu ha).pow 3)
  have hl := add_left (add_left hmat (hv.mul htar) (by push_cast; linarith)) htar
    (by push_cast; linarith)
  have ho := add_right (fixed 3) (mul_left (mul_left (succ_rate hk ha) he)
    (add_left hd (fixed 10) le_rfl)) ha
  have hscan := mul_left (mul_left (mul_left (hv.mul hu) (succ_rate he le_rfl)) (fixed 20)) hs
  have hout := mul_left (mul_right (fixed 20) (hu.pow 2)) hs
  refine retag (add_left (add_left (add_left (hp.add hl) ho ?_) hscan ?_) hout ?_) ?_
  all_goals first
    | apply le_max_of_le_right; push_cast; linarith
    | congr 1; ring


/-- Any alternative preparation at the target rate suffices for this
reconstruction when the reconstruction order grows at most like Y³. -/
theorem finish_target (hk : ScaleRate k a) (ha : 0 ≤ a) (hu : a ≤ 3/√12)
    (hp : ScaleRate P (√12)) :
    ScaleRate (fun n => finishWork (3*dimension n-1) (k n) (P n) (2^(3*dimension n-1))
      (cellWork (3*dimension n-1) (k n)) (outputWork (3*dimension n-1) (k n))) (√12) := by
  have g : Growth (fun n => radixY (dimension n) n) dimension (√12)⁻¹ :=
    ⟨by positivity, radix_rate tuning, fun _ => tuning.dim_pos, tuning.dim_over_scale⟩
  apply retag (finish_rate g hk ha hp)
  apply max_eq_left
  have he : 4*(3/√12) = √12 := by
    rw [← mul_div_assoc,div_eq_iff (by positivity),← sq,sq_sqrt (by norm_num)]
    norm_num
  linarith

/-- Even replacing preparation by a target-rate implementation leaves
a Y¹⁶ allowance in the present quartic-order reconstruction. -/
theorem quartic_finish (hp : ScaleRate P (√12)) :
    ScaleRate (fun n =>
      let m := 3*dimension n-1
      let l := TightDegree.order (radixY (dimension n) n) (dimension n)
      finishWork m l (P n) (2^m) (cellWork m l) (outputWork m l)) (16/√12) := by
  have g : Growth (fun n => radixY (dimension n) n) dimension (√12)⁻¹ :=
    ⟨by positivity, radix_rate tuning, fun _ => tuning.dim_pos, tuning.dim_over_scale⟩
  apply retag (finish_rate g g.tight_order (by positivity) hp)
  rw [← mul_assoc,← div_eq_mul_inv,show (4:ℝ)*4 = 16 by norm_num]
  apply max_eq_right
  rw [le_div_iff₀ (by positivity),← sq,sq_sqrt (by norm_num)]
  norm_num

end ECSolve.PaperRate
