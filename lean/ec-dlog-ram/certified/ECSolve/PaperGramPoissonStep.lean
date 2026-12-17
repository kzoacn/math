import ECSolve.PaperGramPoisson

noncomputable section
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication BinaryEC.ThetaPoisson
open scoped Real
variable {d : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice d

def rest (x : Vec (d+1)) : Vec d := fun i => x i.succ

theorem split_sum {F : BinaryEC.Duplication.Lattice (d+1) → ℂ} (h : Summable F) :
    (∑' x, F x) = ∑' n : ℤ, ∑' y : Pt, F (Fin.cons n y) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
  exact (e.tsum_eq F).symm.trans (e.summable_iff.mpr h).tsum_prod

theorem rest_cons (x : ℤ) (y : Pt) (a : Vec (d+1)) :
    rest (embed (Fin.cons x y) - a) = embed y - rest a := by
  funext i
  simp [rest,embed]

theorem sum_primal {T : Period d} (ht : PositiveImag T) (a b : Vec d) :
    Summable (primal T a b) := by
  apply Summable.of_norm
  simp only [primal,norm_mul,wave_norm,mul_one,decay_norm,← base_norm]
  exact ht.absolute a

theorem sum_dual {T : Period d} (ht : PositiveImag T) (a b : Vec d) :
    Summable (dual T a b) := by
  apply Summable.of_norm
  simp only [dual,norm_mul,wave_norm,mul_one,decay_norm,← base_norm]
  exact ht.absolute b

theorem zero_transform (T S : Period 0) : Transform T S 1 := by
  intro a b
  simp [primal,dual,sqdist,dot,wave_zero,decay]

def modeFactor (p a b : ℝ) (j : ℤ) := decay (((j:ℝ)-b)^2/p) * wave (-a*(j:ℝ))

def shift (b l : Vec d) (x : ℝ) : Vec d := fun i => b i + x*l i

theorem shift_dot (b l x : Vec d) (z : ℝ) :
    dot (shift b l z) x = dot b x + z * dot l x := by
  simp [shift,dot,add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]

theorem intermediate {p : ℝ} (hp : 0 < p) {R : Period d} (hr : PositiveImag R)
    (a b : Vec (d+1)) (l : Vec d) :
    Summable (Function.uncurry fun (j : ℤ) (y : Pt) =>
      modeFactor p (a 0) (b 0) j * primal R (rest a) (shift (rest b) l (j-b 0)) y) := by
  have hs := mode_summable (z := Complex.I*p) (by simpa using hp) (a 0) (b 0)
  simp_rw [mode_real hp] at hs
  apply Summable.of_norm
  simp only [Function.uncurry,primal,norm_mul,wave_norm,mul_one,decay_norm,← base_norm]
  have hm : Summable (fun j => ‖modeFactor p (a 0) (b 0) j‖) := hs
  have ha : Summable (fun y => ‖base R (embed y - rest a)‖) := hr.absolute (rest a)
  exact hm.mul_of_nonneg ha (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem head_transform {p : ℝ} (hp : 0 < p) (T : Period (d+1)) (R : Period d)
    (l : Vec d) (h : ∀ x, sqdist T x = p*(x 0 + dot l (rest x))^2 + sqdist R (rest x))
    (a b : Vec (d+1)) (y : Pt) :
    (∑' n : ℤ, primal T a b (Fin.cons n y)) = (1 / (Real.sqrt p:ℂ)) *
      ∑' j : ℤ, modeFactor p (a 0) (b 0) j *
        primal R (rest a) (shift (rest b) l (j-b 0)) y := by
  let t := embed y - rest a
  let w := a 0 - dot l t
  let m := decay (sqdist R t) * wave (dot (rest b) t - b 0 * dot l t)
  calc
    _ = m * ∑' n : ℤ, decay (p*((n:ℝ)-w)^2) * wave (b 0 * ((n:ℝ)-w)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hd : dot b (embed (Fin.cons n y) - a) =
          b 0 * ((n:ℝ) - a 0) + dot (rest b) t := by
        unfold dot
        rw [Fin.sum_univ_succ]
        simp [embed,rest,t]
      rw [primal,h,rest_cons,hd,Pi.sub_apply,show embed (Fin.cons n y) 0 = (n:ℝ) by
        simp [embed],decay_add]
      unfold m w
      rw [mul_mul_mul_comm _ (wave _),← wave_add,mul_comm (decay (sqdist R t)),
        sub_sub_eq_add_sub,add_sub_right_comm]
      refine congrArg₂ (· * ·) rfl (congrArg wave ?_)
      ring
    _ = _ := by
      rw [scalar hp,mul_left_comm]
      apply congrArg ((1 / (Real.sqrt p:ℂ)) * ·)
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      unfold modeFactor primal m w
      rw [mul_mul_mul_comm _ (wave _),← wave_add,mul_mul_mul_comm _ (wave _),← wave_add,
        mul_comm (decay (sqdist R t)),shift_dot]
      refine congrArg₂ (· * ·) rfl (congrArg wave ?_)
      unfold t
      ring

theorem dual_step (p : ℝ) (S : Period (d+1)) (U : Period d)
    (l : Vec d) (h : ∀ x, sqdist S x = (x 0)^2/p + sqdist U (shift (rest x) l (-x 0)))
    (a b : Vec (d+1)) (j : ℤ) (y : Pt) :
    dual S a b (Fin.cons j y) =
      modeFactor p (a 0) (b 0) j * dual U (rest a) (shift (rest b) l (j-b 0)) y := by
  have hd : dot (-a) (embed (Fin.cons j y)) =
      -a 0 * (j:ℝ) + dot (-rest a) (embed y) := by
    unfold dot
    rw [Fin.sum_univ_succ]
    simp [embed,rest]
  have hs : shift (embed y - rest b) l (-((j:ℝ)-b 0)) =
      embed y - shift (rest b) l (j-b 0) := by
    funext i
    simp only [shift,Pi.sub_apply]
    ring
  unfold dual modeFactor
  rw [h,rest_cons,hd,Pi.sub_apply,show embed (Fin.cons j y) 0 = (j:ℝ) by
    simp [embed],hs,decay_add,wave_add,mul_mul_mul_comm]

theorem transform_step {p : ℝ} (hp : 0 < p) {T S : Period (d+1)} {R U : Period d}
    (ht : PositiveImag T) (hs : PositiveImag S) (hr : PositiveImag R)
    (l : Vec d) (h : ∀ x, sqdist T x = p*(x 0 + dot l (rest x))^2 + sqdist R (rest x))
    (k : ∀ x, sqdist S x = (x 0)^2/p + sqdist U (shift (rest x) l (-x 0)))
    {r : ℂ} (ih : Transform R U r) :
    Transform T S (1 / (Real.sqrt p:ℂ) * r) := by
  intro a b
  have hm := (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).summable_iff.mpr (sum_primal ht a b)
  have hx : Summable (Function.uncurry fun (n : ℤ) (y : Pt) => primal T a b (Fin.cons n y)) := hm
  rw [split_sum (sum_primal ht a b),← hx.tsum_comm,split_sum (sum_dual hs a b)]
  simp_rw [head_transform hp T R l h,dual_step p S U l k]
  rw [tsum_mul_left,(intermediate hp hr a b l).tsum_comm,mul_assoc]
  apply congrArg ((1 / (Real.sqrt p:ℂ)) * ·)
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [tsum_mul_left,ih,tsum_mul_left,mul_left_comm]

end ECSolve.Gaussian.Gram
