import ECSolve.PaperSphereGridSupport

noncomputable section
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Digits Primary ShortBox Lifted Grid Finset Windows Signed.Compress
open Newton.Formula (Coset)
open scoped Classical
variable {A m g k V B a lo hi J : ℕ}
open Damping Real

def coords (B : ℕ) (c : Coset m g) (v : Variables a m g) : Fin a ⊕ Grid.Axis m g → ℤ :=
  Sum.elim (center B v.1) (flat (inflate c v.2))

theorem coords_inj (B : ℕ) (c : Coset m g) : Function.Injective (coords (a:=a) B c) := by
  intro x y h
  apply Prod.ext
  · funext i
    simpa [coords,center] using congrFun h (.inl i)
  have he : inflate c x.2 = inflate c y.2 :=
    flat_inj (funext fun i => congrFun h (.inr i))
  simpa using congrArg Newton.Formula.high he

def scale (A m V J : ℕ) := V + cutoff A m + J + 1

theorem energy_lower (l : Weights A m) (V J B : ℕ) (c : Coset m g) (x : Variables a m g) :
    (∑ i, (coords B c x i:ℝ)^2) / scale A m V J ≤ energy (scales l V J g) (norms B c x) := by
  have he : ∑ i, (coords B c x i:ℝ)^2 = ∑ j, (norms B c x j:ℝ) := by
    have hn : 0 ≤ Sphere.energy (center B x.1) := sum_nonneg fun _ _ => sq_nonneg _
    rw [Fintype.sum_sum_type,Fin.sum_univ_succ]
    simp only [coords,Sum.elim_inl,Sum.elim_inr,Grid.flat_square,norms,
      Fin.cons_zero,Fin.cons_succ,SphereGrid.norm]
    congr 1
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
    simp [Sphere.energy]
  rw [he,sum_div]
  refine sum_le_sum fun i _ => ?_
  have hh : (scales l V J g i).width ≤ scale A m V J := by
    cases i using Fin.cases
    · simp [scales,scale]
    · rename_i i _
      cases i using Fin.cases <;> simp [scales,Grid.axes,scale] <;> omega
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (scales l V J g i).positive)
    (by exact_mod_cast hh)

def bits (A m V J g a : ℕ) :=
  Nat.clog 2 (2*(scale A m V J+1)) * (a+(2*g+1)*m)

variable (l : Weights A m) (V J B : ℕ) (c : Coset m g)
theorem mass_bound (u : Variables a m g → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    Summable (Damping.mass (scales l V J g) π (norms B c) u) ∧
    ∑' x, Damping.mass (scales l V J g) π (norms B c) u x ≤ 2^bits A m V J g a := by
  have hs : 1 ≤ (scale A m V J:ℝ) := by exact_mod_cast (by unfold scale; omega : 1 ≤ scale A m V J)
  have hp (S : Finset (Variables a m g)) :
      ∑ x ∈ S, Damping.mass (scales l V J g) π (norms B c) u x ≤ 2^bits A m V J g a := by
    refine le_trans (b := ∑ x ∈ S, exp (-(∑ i, (coords B c x i:ℝ)^2)/scale A m V J)) ?_
      ((Grid.lattice (coords B c) (coords_inj B c) _ hs S).trans ?_)
    · refine sum_le_sum fun x _ => (mul_le_of_le_one_left (exp_pos _).le (hu x)).trans ?_
      rw [neg_div,neg_div]
      apply exp_le_exp.mpr
      have h := energy_lower l V J B c x
      nlinarith [energy_nonneg (scales l V J g) (norms B c x),pi_gt_three]
    · rw [Fintype.card_sum,Fintype.card_fin,Grid.dimension,bits,pow_mul (2:ℝ)]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*(scale A m V J+1))
  have hn : 0 ≤ Damping.mass (scales l V J g) π (norms B c) u :=
    fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le
  exact ⟨summable_of_sum_le hn hp,Real.tsum_le_of_sum_le hn hp⟩



def width (A m V g r B a : ℕ) :=
  Nat.clog 2 (Sphere.alphabet B a)*a + Grid.widthBits A m V g r

def side (w : Fin k → Interval) (x : Variables a m g → Fin k → ℤ)
    (v : Variables a m g) :=
  if accept w (x v) then factorAt l (inflate c v.2) else 0

theorem allowance {r : ℕ} (hr : Grid.Small l r) (d : Fin m → ℕ)
    (w : Fin k → Interval) (x : Variables a m g → Fin k → ℤ) :
    ∑ v ∈ space A V B a lo hi J c d, (side l c w x v).natAbs ≤
      (2*1)^width A m V g r B a := by
  have hg : (space A V B a lo hi J c d).card ≤
      Sphere.alphabet B a ^ a * (2*(rad A m V+1))^((2*g+1)*m) := by
    rw [space,card_product]
    apply Nat.mul_le_mul
    · apply card_image_le.trans
      simpa [Word] using card_le_univ (Sphere.shell B a lo hi J)
    · exact card_image_le.trans ((card_filter_le _ _).trans (Grid.card d))
  trans (space A V B a lo hi J c d).card * (2^r)^g
  · rw [← smul_eq_mul (space A V B a lo hi J c d).card,← sum_const]
    refine sum_le_sum fun v _ => ?_
    unfold side
    split
    · rw [factorAt,Int.natAbs_prod]
      simpa using prod_le_prod (s := (univ : Finset (Fin g))) fun i _ =>
        hr (index (cutoff A m) ((inflate c v.2).1 i))
    · simp
  rw [mul_one,width,Grid.widthBits,pow_add,pow_add,pow_mul 2 r g,pow_mul 2,
    pow_mul 2,← mul_assoc]
  exact Nat.mul_le_mul_right _ (hg.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)))

theorem axis_bound {r : ℕ} (hr : Grid.Small l r) (i : Fin (g+2)) (j : ℕ) :
    ‖(scales l V J g i).weight j‖ ≤ (2:ℝ)^r := by
  cases i using Fin.cases
  · simp only [scales,Fin.cons_zero]
    split
    · rw [norm_one]
      exact one_le_pow₀ (by norm_num)
    · simp
  exact Grid.axis_bound l hr _ _

end ECSolve.FineDigits.SphereGrid
