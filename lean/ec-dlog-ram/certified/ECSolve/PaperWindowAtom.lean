import ECSolve.PaperWindowMass

noncomputable section
namespace ECSolve.ShortBox.Window
open Finset Lifted ECIdentity.HalfGrid
variable {d n : ℕ} {Z : Type} (u : Z → ℂ) (X Y : Z → Fin d → ℝ)
  (ε D : ℝ) (M : ℕ) (b : Fin d → Bool)

theorem integer_norm (x y : ℝ) (c : Bool) (j k : ℤ) :
    ‖Endpoint.integerMode D x y M c j k‖ ≤ 1 := by
  rw [Endpoint.integerMode, Complex.exp_add, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
  have hu := norm_wave D (2*j+1) (if c then y else x)
  have hk := norm_wave (M:ℝ) (2*j+1) (k:ℝ)
  rw [wave,Complex.ofReal_natCast,Complex.ofReal_intCast] at hk
  unfold wave at hu
  rw [hu,hk,one_mul,mul_one]
  exact weight_le_one _ _

def atom (x : Variables (d+d) n × Z) :=
  u x.2 * ∏ i, damping ε (X x.2 i) * Endpoint.integerMode D (X x.2 i) (Y x.2 i) M (b i)
    (x.1.1 (Fin.castAdd d i)) (x.1.1 (Fin.natAdd d i))

theorem atom_norm (he : 0 ≤ ε) (x : Variables (d+d) n × Z) :
    ‖atom u X Y ε D M b x‖ ≤ ‖u x.2‖ := by
  rw [atom,norm_mul,norm_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (damping_le_one he _)).trans
    (integer_norm _ _ _ _ _ _ _)

open Damping Real
variable (t : Tree (d+d) n) (e w : ℕ) (y : Vec (d+d) → Vec (d+d))

theorem atom_mass (he : 0 ≤ ε) (hs : Summable fun z => ‖u z‖)
    (r : ℕ) (hr : ∑' z, ‖u z‖ ≤ 2^r) :
    let f := Damping.mass (axes t e w) π (fun x => indices t e y x.1)
      (atom (n := n) u X Y ε D M b)
    Summable f ∧ ∑' x, f x ≤ 2^(bits t e w + r) :=
  joint_mass t e w y _ _ (fun _ => norm_nonneg _) hs r hr (atom_norm u X Y ε D M b he)

theorem atom_sum (he : 0 ≤ ε) (hs : Summable fun z => ‖u z‖) :
    exactSum (axes t e w) (fun x => indices t e y x.1) (atom (n := n) u X Y ε D M b) =
    exactSum (axes t e w) (indices t e y) (fun p => Endpoint.kernel u X Y ε D M b p.1) := by
  let g := fun p => Damping.value (axes t e w) (indices t e y p)
  have hg : Summable fun p => ‖g p‖ := by
    let S := (Endpoint.domain d w).sigma fun v => support t e (y v)
    let proj := fun q : Σ _ : Vec (d+d), Trail (d+d) n => (q.1,q.2)
    apply summable_of_ne_finset_zero (s := S.image proj)
    rintro ⟨v,z⟩ h
    simp only [g,domain_value]
    split
    next hv =>
      rw [outside t e _ z (fun hz => h (mem_image.mpr
        ⟨⟨v,z⟩,mem_sigma.mpr ⟨hv,hz⟩,rfl⟩)),norm_zero]
    · exact norm_zero
  have ha : Summable fun x : Variables (d+d) n × Z => atom u X Y ε D M b x * g x.1 := by
    refine Summable.of_norm_bounded (hg.mul_of_nonneg hs (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)) fun x => ?_
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (atom_norm u X Y ε D M b he x) (norm_nonneg _)
  refine ha.tsum_prod.trans ?_
  unfold Damping.exactSum
  apply tsum_congr
  intro p
  simp only
  rw [tsum_mul_right]
  rfl
end ECSolve.ShortBox.Window
