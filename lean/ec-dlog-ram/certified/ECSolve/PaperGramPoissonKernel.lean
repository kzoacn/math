import ECSolve.PaperGramPoisson
noncomputable section
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication BinaryEC.ThetaPoisson
open scoped Real
variable {d : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice d

def freq (C : Fin d → Vec d) (g u : Vec d) : Vec d :=
  fun j => 4 * (∑ i, C i j * u i) + g j

theorem freq_dot (C : Fin d → Vec d) (g u v : Vec d) :
    dot (freq C g u) v = 4 * bil C u v + dot g v := by
  unfold dot bil freq
  rw [Finset.sum_comm (f := fun i j => C i j * u i * v j),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul,mul_assoc,Finset.sum_mul]

def transformed (T S : Period d) (a a' : Vec d) (C : Fin d → Vec d)
    (f g : Vec d) (c : ℝ) (u k : Pt) :=
  decay (sqdist T (embed u - (a+a'))) *
  decay (sqdist S (embed k - freq C g (embed u))) *
  wave (dot f (embed u) + c - dot (a-a') (embed k - freq C g (embed u)))

set_option maxHeartbeats 300000 in
theorem kernel_poisson {τ S : Period d} {r : ℂ}
    (ht : PositiveImag τ) (hp : Transform (scale 2 τ) S r)
    (a a' : Vec d) (C : Fin d → Vec d) (f g : Vec d) (c : ℝ) :
    (∑' p, kernel τ a a' C f g c p) =
      r * ∑' u, ∑' k, transformed (scale 2 τ) S a a' C f g c u k := by
  rw [(kernel_abs ht a a' C f g c).of_norm.tsum_prod,← tsum_mul_left]
  refine tsum_congr fun u => ?_
  let b := freq C g (embed u)
  let m := decay (sqdist (scale 2 τ) (embed u - (a+a'))) *
    wave (dot f (embed u) + c + dot b (a-a'))
  calc
    _ = m * ∑' v, primal (scale 2 τ) (a-a') b v := by
      rw [← tsum_mul_left]
      refine tsum_congr fun v => ?_
      have h : dot b (embed v - (a-a')) = dot b (embed v) - dot b (a-a') := by
        simp [dot,mul_sub,Finset.sum_sub_distrib]
      simp only [kernel,base_norm,primal,m,h,decay]
      rw [mul_mul_mul_comm _ (wave _),← wave_add]
      unfold b
      rw [freq_dot C g (embed u) (embed v)]
      refine congrArg₂ (· * ·) rfl ?_
      apply congrArg wave
      ring
    _ = _ := by
      rw [hp,mul_left_comm]
      apply congrArg (r * ·)
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have h : dot (- (a-a')) (embed k) = -dot (a-a') (embed k) := by
        simp only [dot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
      have ht' : dot (a-a') (embed k - b) = dot (a-a') (embed k) - dot b (a-a') := by
        simp [dot,mul_sub,Finset.sum_sub_distrib,mul_comm]
      simp only [m,dual,h,transformed]
      rw [mul_mul_mul_comm _ (wave _),← wave_add]
      change _ = _ * wave (_ + c - dot (a-a') (embed k - b))
      rw [ht']
      refine congrArg₂ (· * ·) rfl ?_
      apply congrArg wave
      ring
end ECSolve.Gaussian.Gram
