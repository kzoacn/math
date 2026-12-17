import ThetaStates

/-!
# Rational factors of the Poisson multiplier

At a Poisson step the pivot belongs to the centred period immediately
before the step. Its rational coordinates come from that prefix of the
visit. The same induction constructs the complex transport, the bounds on
the parameter map and the ordered list of inverse square roots.

`runs_with_samples_and_roots` selects one family of runs whose scalar,
sample states and matrix bounds all have these certificates.
-/

noncomputable section

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real

/-- The scalar is the product of k inverse roots on the branch used in
the Poisson identity. Both pivot coordinates have reduced fractions of
height at most H bits in the sense of `FractionBits`. -/
def RootFactors (k H : ℕ) (C : ℂ) : Prop :=
  ∃ a b : Fin k → ℚ, (∀ i, 0 < b i ∧ FractionBits (a i) H ∧ FractionBits (b i) H) ∧
    C = ∏ i, (ThetaPoisson.root ((a i:ℂ) + (b i:ℂ)*Complex.I))⁻¹

namespace RootFactors

variable {k H : ℕ} {C : ℂ}

theorem start (H : ℕ) : RootFactors 0 H 1 :=
  ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩

/-- Append the new pivot after all the earlier pivots. -/
theorem append (hC : RootFactors k H C) {u v : ℚ} (hv : 0 < v)
    (hu : FractionBits u H) (hv' : FractionBits v H) :
    RootFactors (k+1) H (C / root ((u:ℂ) + (v:ℂ)*Complex.I)) := by
  obtain ⟨a,b,h,he⟩ := hC
  refine ⟨Fin.snoc a u,Fin.snoc b v,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using And.intro hv (And.intro hu hv')
    · simpa only [Fin.snoc_castSucc] using h j
  · rw [Fin.prod_univ_castSucc,he,div_eq_mul_inv]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]

theorem pivot {ι : Type*} {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
    (hC : RootFactors k H C) (hy : 0 < z.im)
    (hq : QPeriod (period z t W)) (hs : Shared (period z t W) H) :
    RootFactors (k+1) H (C / root z) := by
  let i : Axis ι := .inl ()
  have h : QComplex z := hq i i
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  have hv' : 0 < v := Rat.cast_pos.mp (hv.symm ▸ hy : (0:ℝ) < v)
  have he : (u:ℂ) + (v:ℂ)*Complex.I = z := by
    rw [← Complex.ofReal_ratCast,← Complex.ofReal_ratCast,hu,hv,Complex.re_add_im]
  have hstep := hC.append hv' (hs.real i i hu) (hs.imag i i hv)
  rwa [he] at hstep

end RootFactors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T₀ T M N : Full ι} {stage : Stage} {k H : ℕ} {R L : ℝ}

/-- Keep the factorization as part of the induction that transports the
theta series. Only the centred prefixes require a pivot height bound. -/
theorem Visit.controlled_with_roots (hv : Visit T₀ stage k T M N)
    (h₀ : Seed T₀ R) (hp : Pos T₀) (hi : Within T₀ L) (hq : QPeriod T₀)
    (hh : ∀ {j : ℕ} {U V W : Full ι}, Visit T₀ .centered j U V W → Shared U H) :
    ∃ C F, Transport T₀ T M N C F ∧
      Controlled (envelope (Fintype.card (Axis ι)) R L) (moves k stage) F ∧
      RootFactors k H C := by
  let r := Fintype.card (Axis ι)
  let Q := envelope r R L
  have hQ : 0 ≤ Q := zero_le_one.trans (envelope_one _ h₀.one _)
  induction hv with
  | start =>
    refine ⟨1,id,⟨h₀.symm,hp,Matrix.mul_one _,Amplitude.start,Generated.start,
      fun p => (one_mul _).symm,fun _ _ _ h => h⟩,?_,RootFactors.start H⟩
    intro p d B _ hg hb
    simp only [moves,mul_zero,pow_zero,mul_one,id_eq]
    exact ⟨hg,hb⟩
  | @basis k T M N prev U hu hf ih =>
    obtain ⟨C,F,h,hF,hC⟩ := ih
    obtain ⟨hU,hI⟩ := prev.both_bases h₀ hp hi hu hf
    have hu' := det_unit_complex U hu
    refine ⟨C,moveBasis U ∘ F,⟨basis_symm _ _ h.symm,h.pos.basis U hu,?_,
      h.amplitude.basis hu' (fun _ _ => Gaussian.intCast _)
        (by rw [complex_inverse _ hu]; exact fun _ _ => Gaussian.intCast _),
      .basis U hu h.generated,?_,?_⟩,?_,hC⟩
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (complexMat U),mul_nonsing_inv _ hu',
        Matrix.one_mul,Matrix.mul_assoc,h.represented]
    · intro p
      rw [h.values p,eval_basis T U hu]
      rfl
    · intro p q D hl
      exact (h.linked p q D hl).basis U hu
    · intro p d B he hg hb
      obtain ⟨hg',hb'⟩ := hF p d B he hg hb
      simp only [moves,pow_succ,← mul_assoc]
      exact ⟨hg'.basis U hu,hb'.basis hQ hu hU hI⟩
  | @shift k T M N prev hs _ ih =>
    obtain ⟨C,F,h,hF,hC⟩ := ih
    have hs' := center_symm hs
    have hH := prev.shift_bound h₀ hp hi
    refine ⟨C,moveShift (centerMatrix T) ∘ F,⟨?_,h.pos.shift _,?_,h.amplitude,
      .shift _ hs' h.generated,?_,?_⟩,?_,hC⟩
    · rw [recenter,transpose_sub,h.symm,complexMat_symmetric.mpr hs']
    · rw [recenter,Matrix.sub_mul,h.represented]
    · intro p
      rw [h.values p,eval_shift T _ hs']
      rfl
    · intro p q D hl
      exact (h.linked p q D hl).shift _ hs'
    · intro p d B he hg hb
      obtain ⟨hg',hb'⟩ := hF p d B he hg hb
      rw [show moves k .centered = moves k .framed + 1 from rfl,pow_succ,← mul_assoc]
      exact ⟨hg'.shift he _,hb'.shift hQ hH⟩
  | @poisson k M N z t W prev hy ih =>
    obtain ⟨C,F,h,hF,hC⟩ := ih
    have hw : Wᵀ = W := by
      ext i j
      exact congrArg (fun A : Full ι => A (.inr i) (.inr j)) h.symm
    have hz := positive_im_ne_zero hy
    have hroots := hC.pivot hy (rational_periods prev.chain hq) (hh prev)
    refine ⟨C/root z,turn ∘ F,⟨after_symmetric z t hw,h.pos.after_step,
      (row_change hz t W M N h.represented).2.1,
      h.amplitude.poisson hz t W h.represented (root_sq z),.poisson h.generated,
      fun p => (h.values p).trans (eval_poisson h.pos C (F p)),?_⟩,?_,hroots⟩
    · intro p q D hl
      exact (h.linked p q D hl).poisson hz hw
    · intro p d B he hg hb
      obtain ⟨hg',hb'⟩ := hF p d B he hg hb
      rw [show moves (k+1) .ready = moves k .centered + 1 by simp only [moves];omega,
        pow_succ,← mul_assoc]
      exact ⟨hg'.turn,hb'.turn (gain_lower _ hQ)⟩

open BinaryEC.Smoothing

variable {n p B m P I d : ℕ} {A : Matrix (Axis ι) (Axis ι) ℤ}
  {a : Axis ι → ℤ} {b : Axis ι → ℕ} {l : Axis ι → ℝ} {c : Plan (depth P b)}
  {D : FinalBasis A m b c}

/-- The actual centred prefixes supply the height bound via `Visit.heights`.
The multiplier of the resulting run is the one in the exact transport. -/
theorem run_controlled_with_roots
    (hv : Visit (initial A m b (codes c)) .framed D.k D.T D.M D.N)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I) :
    let r := Fintype.card (Axis ι)
    let R := initialScale m b (codes c)
    ∃ w : Run D, Controlled (envelope r R ((2:ℝ)^I+R)) (moves D.k .framed) w.F ∧
      RootFactors D.k (periodBits r P I) w.C := by
  let r := Fintype.card (Axis ι)
  have hm : 0 < m := by exact_mod_cast h.denom
  have h₀ := seed_initial A hs hm hb (codes_pos c)
  have hprefix : ∀ {j : ℕ} {U V W : Full ι},
      Visit (initial A m b (codes c)) .centered j U V W → Shared U (periodBits r P I) :=
    fun prev => (prev.heights h hs hA hb hB).2.shared
  obtain ⟨C,F,ht,hf,hC⟩ := hv.controlled_with_roots h₀
    (initial_pos _ _ _ _ hb (codes_pos c)) (initial_within _ hA hm hb (codes_pos c))
    (initial_rational _ _ _ _) hprefix
  have hd : 0 < (imPart (initial A m b (codes c))).det := by
    rw [initial_im,det_diagonal]
    exact Finset.prod_pos (fun i _ => pow_pos
      (div_pos (by exact_mod_cast codes_pos c i) (by exact_mod_cast hb i)) _)
  have hvalid := D.chain.valid h₀.symm (initial_cleared _ _ _ _ hm hb) hd
  exact ⟨⟨C,F,ht,ht.amplitude.bound (fun i => Nat.mul_pos hm (pow_pos (hb i) _)) hvalid.den,
    initial_step_count A hs m b _ hm hb (codes_pos c) D.chain⟩,hf,hC⟩

theorem run_with_states_and_roots
    (hv : Visit (initial A m b (codes c)) .framed D.k D.T D.M D.N)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (hx : BoundedInput A a l I d) :
    let r := Fintype.card (Axis ι)
    let Δ := spacing P r
    ∃ w : Run D, (∀ v ∈ rectangles P c, ∀ x, Sample x →
      StateGrid (stateDen P m d) (w.states a l Δ v x) ∧
      StateBound ((2:ℝ)^(stateBits r P I)) (w.states a l Δ v x)) ∧
      RootFactors D.k (periodBits r P I) w.C := by
  let r := Fintype.card (Axis ι)
  obtain ⟨w,hw,hC⟩ := run_controlled_with_roots hv h hs hb hB hx.numerator
  refine ⟨w,?_,hC⟩
  intro v hv' x hs'
  obtain ⟨hg,hb'⟩ := initial_samples h hb hB hx hv' hs'
  obtain ⟨hs₁,hs₂⟩ := hw _ _ _ (stateDen_even _ _ _) hg hb'
  have hr := scale_fits h hB c
  have hQ := envelope_fits r hr ((Fits.pow_two I).add hr)
  have hj : moves D.k .framed ≤ 12*P+2 := by
    have hk := steps_polynomial h hs hb hB hv.chain
    simp only [moves]
    omega
  have hmoves := ((gain_fits r hQ).pow (moves D.k .framed)).mono (Nat.mul_le_mul_left _ hj)
  exact ⟨hs₁,hs₂.mono ((start_fits r P I).mul hmoves).2⟩

/-- The same run at each plan certifies the matrix bounds and all sample
states, with exactly one rational pivot factor per Poisson step. -/
theorem runs_with_samples_and_roots (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (hx : BoundedInput A a l I d) :
    let r := Fintype.card (Axis ι)
    let Δ := spacing P r
    ∃ (D : ∀ c : Plan (depth P b), FinalBasis A m b c) (runs : ∀ c, Run (D c)),
      (∀ c, let F := D c
        Visit (initial A m b (codes c)) .framed F.k F.T F.M F.N ∧
        F.k ≤ 4*P ∧
        MatrixData F.T F.M F.N (operandBits r P I) (columnBits r P I) (scaleBits r P) (4*P)) ∧
      (∀ c v, v ∈ rectangles P c → ∀ x, Sample x →
        StateGrid (stateDen P m d) ((runs c).states a l Δ v x) ∧
        StateBound ((2:ℝ)^(stateBits r P I)) ((runs c).states a l Δ v x)) ∧
      (∀ c, RootFactors (D c).k (periodBits r P I) (runs c).C) := by
  have hm : 0 < m := by exact_mod_cast h.denom
  choose D hd using fun c : Plan (depth P b) => sized_final_exists A hs hm hb c
  choose runs hr using fun c => run_with_states_and_roots (hd c).1 h hs hb hB hx
  exact ⟨D,runs,fun c => ⟨(hd c).1,(hd c).1.heights h hs hx.numerator hb hB⟩,
    fun c => (hr c).1,fun c => (hr c).2⟩

end BinaryEC.ThetaBox
