import ECSolve.PaperWindowEnergy

namespace ECSolve.ShortBox.Window
open Lifted Finset Damping Real
variable {m n : ℕ} (t : Tree m n) (e w : ℕ) (y : Vec m → Vec m)

def bits := Nat.clog 2 (2*(widthSum t e w+1)) * ((2*n+1)*m)

theorem joint_mass {Z : Type} (u : Variables m n × Z → ℂ) (v : Z → ℝ)
    (hv : 0 ≤ v) (hs : Summable v) (b : ℕ) (hb : ∑' z, v z ≤ 2^b)
    (hu : ∀ x, ‖u x‖ ≤ v x.2) :
    let f := Damping.mass (axes t e w) π (fun x => indices t e y x.1) u
    Summable f ∧ ∑' x, f x ≤ 2^(bits t e w + b) := by
  intro f
  let g := fun p => exp (-(∑ i, (Grid.flat (encode t e y p) i:ℝ)^2)/widthSum t e w)
  have hn : 0 ≤ g := fun _ => (exp_pos _).le
  have hp (S : Finset (Variables m n)) : ∑ p ∈ S, g p ≤ 2^bits t e w := by
    have ht : 1 ≤ (widthSum t e w:ℝ) := by exact_mod_cast positive t e w
    refine (Grid.lattice _ (Grid.flat_inj.comp (encode_inj t e y)) _ ht S).trans ?_
    rw [Grid.dimension,bits,pow_mul (2:ℝ)]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*(widthSum t e w+1))
  have hg := summable_of_sum_le hn hp
  have h := hg.mul_of_nonneg hs hn hv
  have hf : 0 ≤ f := fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le
  have hl (x : Variables m n × Z) : f x ≤ g x.1 * v x.2 := by
    rw [mul_comm]
    refine mul_le_mul (hu x) ?_ (exp_pos _).le (hv _)
    unfold g
    rw [neg_div,neg_div]
    apply exp_le_exp.mpr
    have he := lower t e w y x.1
    nlinarith [energy_nonneg (axes t e w) (indices t e y x.1),pi_gt_three]
  have hf' := Summable.of_nonneg_of_le hf hl h
  refine ⟨hf', (hf'.tsum_le_tsum hl h).trans ?_⟩
  rw [h.tsum_prod,pow_add]
  simp_rw [tsum_mul_left,tsum_mul_right]
  exact mul_le_mul (Real.tsum_le_of_sum_le hn hp) hb (tsum_nonneg hv) (by positivity)

end ECSolve.ShortBox.Window
