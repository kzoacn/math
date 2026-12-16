import ECSolve.PaperThetaGrowth

/-! Cusp boundedness from the weight-one law and the uniform growth estimate. -/
noncomputable section
namespace ECSolve.ShortBox.Theta
open UpperHalfPlane Filter Function ModularForm SlashInvariantFormClass
open scoped MatrixGroups Pointwise
variable {A : ℕ} (z : Label A 1)

theorem strip_bound (g : GL (Fin 2) ℝ) (W : ℝ)
    (τ : ℍ) (ht : 1 ≤ τ.im) (hw : |τ.re| ≤ W) :
    |g 1 0| ≤ ‖denom g τ‖ ∧
    ‖denom g τ‖ ≤ (|g 1 0| *(W+1)+|g 1 1|)*τ.im := by
  constructor
  · have h := c_mul_im_sq_le_normSq_denom g τ
    rw [Complex.normSq_eq_norm_sq,← sq_abs (g 1 0 * τ.im),abs_mul,
      abs_of_pos τ.im_pos] at h
    have he : |g 1 0| ≤ |g 1 0| *τ.im := le_mul_of_one_le_right (abs_nonneg _) ht
    nlinarith [norm_nonneg (denom g τ),abs_nonneg (g 1 0)]
  · have hz : ‖(τ:ℂ)‖ ≤ (W+1)*τ.im := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [coe_re,coe_im,abs_of_pos τ.im_pos]
      nlinarith [abs_nonneg τ.re]
    unfold denom
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
      (le_mul_of_one_le_right (abs_nonneg _) ht)

theorem shift_strip {F : ℍ → ℂ} {W : ℝ} (hp : 0 < W)
    (hf : Periodic (F ∘ ofComplex) (W:ℂ)) (τ : ℍ) :
    ∃ u : ℍ, u.im = τ.im ∧ |u.re| ≤ W ∧ F u = F τ := by
  let k := ⌊τ.re/W⌋
  let u := (-(k:ℝ)*W) +ᵥ τ
  refine ⟨u,by simp [u],?_,?_⟩
  · have he : u.re = τ.re - k*W := by unfold u; rw [vadd_re]; ring
    rw [he,abs_of_nonneg (Int.sub_floor_div_mul_nonneg τ.re hp)]
    exact (Int.sub_floor_div_mul_lt τ.re hp).le
  · have he : (τ:ℂ) + (-k) • (W:ℂ) = (u:ℂ) := by
      simp [u,coe_vadd,zsmul_eq_mul,add_comm]
    have hh := hf.zsmul (-k) (τ:ℂ)
    rw [he] at hh
    simpa using hh

theorem slash_strip (γ : SL(2, ℤ)) (W : ℝ) (τ : ℍ)
    (ht : 1 ≤ τ.im) (hw : |τ.re| ≤ W)
    (hc : (Matrix.SpecialLinearGroup.mapGL ℝ γ) 1 0 ≠ 0) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ γ
    ‖(theta z ∣[(1:ℤ)] γ) τ‖ ≤ 9*(|g 1 0|⁻¹ + (|g 1 0| *(W+1)+|g 1 1|)) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ γ
  let D := ‖denom g τ‖
  obtain ⟨hl,hu⟩ := strip_bound g W τ ht hw
  have hd : 0 < D := (abs_pos.mpr hc).trans_le hl
  have hγ : (γ • τ).im = τ.im / D^2 := by
    change (g • τ).im = _
    rw [im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
    simp [g,D]
  rw [SL_slash_apply,norm_mul,zpow_neg,zpow_one,norm_inv]
  change ‖theta z (γ • τ)‖ * D⁻¹ ≤ _
  refine (mul_le_mul_of_nonneg_right (growth z _) (inv_nonneg.mpr hd.le)).trans ?_
  rw [hγ,inv_div,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [add_mul,one_mul,show D^2/τ.im * D⁻¹ = D/τ.im by field_simp]
  exact add_le_add (inv_anti₀ (abs_pos.mpr hc) hl) ((div_le_iff₀ τ.im_pos).mpr hu)

theorem slash_bounded (ht : Transforms z) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (theta z ∣[(1:ℤ)] γ) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ γ
  by_cases hc : g 1 0 = 0
  · exact IsBoundedAtImInfty.slash 1 hc (bounded z)
  let Γ := ECSolve.Theta.group (level A)
  let Δ := ConjAct.toConjAct g⁻¹ • Γ
  have hg : g ∈ 𝒮ℒ := ⟨γ,rfl⟩
  have : Δ.IsArithmetic := Subgroup.isArithmetic_conj_of_mem (inv_mem hg)
  let f : SlashInvariantForm Γ 1 := ⟨theta z,ht⟩
  let W := Δ.strictWidthInfty
  have hp : 0 < W := Δ.strictWidthInfty_pos
  have he : Periodic ((theta z ∣[(1:ℤ)] γ) ∘ ofComplex) (W:ℂ) :=
    periodic_comp_ofComplex (SlashInvariantForm.translate f g)
      Δ.strictWidthInfty_mem_strictPeriods
  rw [IsBoundedAtImInfty,BoundedAtFilter,Asymptotics.isBigO_iff]
  refine ⟨9*(|g 1 0|⁻¹ + (|g 1 0| *(W+1)+|g 1 1|)),?_⟩
  have hy : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  filter_upwards [hy.eventually (eventually_ge_atTop 1)] with τ hτ
  obtain ⟨u,hu,hw,hf⟩ := shift_strip hp he τ
  rw [← hf,Pi.one_apply,norm_one,mul_one]
  exact slash_strip z γ W u (hu.symm ▸ hτ) hw hc

theorem cusps (ht : Transforms z) : AtCusps z := by
  intro c hc
  apply (OnePoint.isBoundedAt_iff_forall_SL2Z (IsCusp.of_isFiniteRelIndex hc)).mpr
  exact fun γ _ => slash_bounded z ht γ

theorem weights_of_transform (m : ℕ) (ht : ∀ z : Label A 1, Transforms z) :
    ∃ c : Fin (cutoff A (m+1)+1) → ℚ, ∀ z : Label A (m+1), ∑ j, c j * coeff A z j = 1 :=
  shell_weights m ht (fun b => cusps b (ht b))

theorem law_of_transform (m : ℕ)
    (ht : ∀ A, 2 ≤ A → Even A → ∀ z : Label A 1, Transforms z) :
    ShellLaw ℚ (m+1) :=
  law_from_binary (fun a ha he =>
    realize (ht a ha he) (fun b => cusps b (ht a ha he b))) m

end ECSolve.ShortBox.Theta
