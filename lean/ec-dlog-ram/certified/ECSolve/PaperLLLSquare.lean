import ECSolve.PaperLLLSourceRate

/-! Completion of a real quadratic Gaussian with linear term.
Only the quadratic part of the phase needs a symmetry hypothesis. -/
namespace ECSolve.Gaussian.Gram.RatForm
open Finset BinaryEC.Duplication
variable {d : ℕ}

noncomputable def action (U : Period d) (y : Vec d) : Vec d :=
  fun i => ∑ j, (U i j).im * y j

theorem action_rest (p : ℝ) (l : Vec d) (U : Period d) (y : Vec (d+1)) :
    rest (action (dualBlock p l U) y) = action U (shift (rest y) l (-y 0)) := by
  funext i
  simp only [action,dualBlock,rest,shift,Fin.sum_univ_succ (n := d),Fin.cons_zero,
    Fin.cons_succ,Complex.mul_I_im,Complex.ofReal_re,neg_mul,sum_mul,← sum_neg_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

theorem action_head (p : ℝ) (l : Vec d) (U : Period d) (y : Vec (d+1)) :
    action (dualBlock p l U) y 0 + dot l (rest (action (dualBlock p l U) y)) = y 0 / p := by
  rw [action_rest]
  simp only [action,dualBlock,dot,sqdist,rest,shift,Fin.sum_univ_succ (n := d),Fin.cons_zero,
    Fin.cons_succ,Complex.mul_I_im,Complex.ofReal_re,neg_mul,add_mul,mul_sum,sum_mul,
    ← sum_neg_distrib]
  rw [sum_comm (f := fun j i => -((U i j).im * l i * y j.succ))]
  rw [add_assoc,add_assoc,← sum_add_distrib,← sum_add_distrib]
  suffices (∑ i, ((∑ j, (U i j).im * l i * l j * y 0) +
      ((∑ j, -((U i j).im * l i * y j.succ)) +
      ∑ j, l i * ((U i j).im * (y j.succ + -(y 0 * l j)))))) = 0 by
    rw [this]
    ring
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_eq_zero fun j _ => by ring

theorem complete {T : Period d} (ht : PositiveImag T) (x y : Vec d) :
    sqdist T x - 2 * dot y x =
      sqdist T (x - action (inversePeriod T) y) - sqdist (inversePeriod T) y := by
  induction d with
  | zero => simp [sqdist,dot]
  | succ d ih =>
    have hp := pivot_pos ht
    let l := coeff T
    let z := shift (rest y) l (-y 0)
    have hd : dot y x = (x 0 + dot l (rest x)) * y 0 + dot z (rest x) := by
      unfold z
      rw [shift_dot]
      have he : dot y x = y 0 * x 0 + dot (rest y) (rest x) := Fin.sum_univ_succ _
      rw [he]
      ring
    have hh := ih (schur_pos ht) (rest x) z
    have hs (v : Vec (d+1)) : (x-v) 0 + dot (coeff T) (rest (x-v)) =
        x 0 + dot l (rest x) - (v 0 + dot l (rest v)) := by
      simp [l,dot,rest,mul_sub,sum_sub_distrib]
      ring
    have hr (v : Vec (d+1)) : rest (x-v) = rest x - rest v := rfl
    rw [hd,pivot_split _ hp,pivot_split _ hp (x-_),hs,hr,inversePeriod,
      action_head,action_rest,dual_split]
    change pivot T * (x 0 + dot l (rest x))^2 + sqdist (schur T) (rest x) - _ =
      _ + sqdist (schur T) (rest x - action (inversePeriod (schur T)) z) -
        (_ + sqdist (inversePeriod (schur T)) z)
    rw [← sub_add_eq_add_sub,sub_add_eq_sub_sub]
    field_simp
    linear_combination pivot T * hh

structure PolyInput (d : ℕ) where
  A : M d
  b : V d
  c : ℚ
  C : M d
  w : V d
  e : ℚ

namespace PolyInput
variable (X : PolyInput d)

noncomputable def G (x : Vec d) := parent (axes X.A) (vec X.b) X.c x
noncomputable def Q (x : Vec d) := parent (axes X.C) (vec X.w) X.e x
noncomputable def value := ∑' x : BinaryEC.Duplication.Lattice d,
  decay (X.G (embed x)) * wave (X.Q (embed x))

def y : V d := fun i => -X.b i / 2

def centered : Data d :=
  let U := (dualData X.A).1
  let a := Vector.ofFn fun i => ∑ j, U i j * X.y j
  ⟨X.A,X.C,fun i => a[i.val],X.w,X.e⟩

def minimum := X.c - ∑ i, ∑ j, (dualData X.A).1 i j * X.y i * X.y j

theorem centered_eq :
    X.centered.view.a = action (inversePeriod (period X.A)) (vec X.y) := by
  rw [inverse_eq]
  funext i
  simp [centered,Data.view,action,period,vec]

theorem minimum_eq :
    (X.minimum:ℝ) = X.c - sqdist (inversePeriod (period X.A)) (vec X.y) := by
  rw [inverse_eq]
  simp [minimum,sqdist,period,vec]

theorem complete_eq (ht : PositiveImag (period X.A)) (x : Vec d) :
    X.G x = X.minimum + sqdist (period X.A) (x-X.centered.view.a) := by
  rw [minimum_eq,centered_eq]
  have hx : X.G x = sqdist (period X.A) x - 2 * dot (vec X.y) x + X.c := by
    simp only [G,parent,bil,sqdist,period,Complex.mul_I_im,Complex.ratCast_re,
      axes,vec,y,dot,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat]
    congr 1
    rw [sub_eq_add_neg,mul_sum,← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [hx,complete ht]
  ring

theorem minimum_nonneg (ht : PositiveImag (period X.A)) (hg : ∀ x, 0 ≤ X.G x) :
    0 ≤ X.minimum := by
  have h := hg X.centered.view.a
  rw [complete_eq X ht,sub_self] at h
  simpa [sqdist] using h

theorem value_eq (ht : PositiveImag (period X.A)) :
    X.value = decay X.minimum * X.centered.view.value := by
  rw [value,Instance.value,series,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [complete_eq X ht,decay_add,mul_assoc,atom,base_norm]
  rfl

theorem summable (ht : PositiveImag (period X.A)) :
    Summable fun x : BinaryEC.Duplication.Lattice d =>
      decay (X.G (embed x)) * wave (X.Q (embed x)) := by
  refine ((atom_abs ht X.centered.view.a X.Q).of_norm.mul_left (decay X.minimum)).congr
    fun x => ?_
  rw [complete_eq X ht,decay_add,mul_assoc,atom,base_norm]
  rfl

def massBits (A : M d) := d + (d*bound A + A₀ d)

theorem value_norm (ht : PositiveImag (period X.A)) :
    ‖X.centered.view.value‖ ≤ 2^massBits X.A := by
  let a := X.centered.view.a
  let T₀ := period X.A
  obtain ⟨p,hp⟩ := nearest_exists ht a
  have hu := table_bound ht (separated X.A ht) hp 0
  rw [T,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hu
  have hl : 1 ≤ Real.exp (Real.pi * sqdist T₀ (embed p-a)) :=
    Real.one_le_exp (mul_nonneg Real.pi_pos.le (ht.nonneg _))
  have hz (i j) : (T₀ i j).re = 0 := by simp [T₀,period]
  have he : theta T₀ a 0 = ((∑' x, ‖atom T₀ a X.Q x‖ : ℝ):ℂ) := by
    rw [theta,Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    simp only [term,atom,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      base_norm]
    rw [base_real hz]
    simp [dot,wave,decay]
  apply (norm_tsum_le_tsum_norm (atom_abs ht a X.Q)).trans
  apply le_trans _ ((le_mul_of_one_le_left (norm_nonneg _) hl).trans hu)
  change _ ≤ ‖theta T₀ a 0‖
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

end PolyInput
end ECSolve.Gaussian.Gram.RatForm
