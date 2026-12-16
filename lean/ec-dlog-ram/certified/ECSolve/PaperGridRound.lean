import ECSolve.PaperGridFourier

noncomputable section
namespace ECSolve.ShortBox.Lifted.Grid
open Finset Windows ECIdentity Scalar
open scoped Classical
variable {A m V g k r : ℕ} (l : Weights A m) (d : Fin m → ℕ)
  (w : Fin k → Interval) (x : Point m g → Fin k → ℤ)

def side (y : Point m g) := if accept w (x y) then factorAt l y else 0

def rad (A m V : ℕ) := max (cutoff A m).sqrt V.sqrt

theorem card (d : Fin m → ℕ) :
    (Free.space A V g d).card ≤ (2*(rad A m V+1))^((2*g+1)*m) := by
  let R := rad A m V
  let S := Icc (-(R:ℤ)) (R:ℤ)
  have hc : S.card ≤ 2*(R+1) := by rw [Int.card_Icc]; omega
  have hs : (Free.space A V g d).image flat ⊆ Fintype.piFinset (fun _ : Axis m g => S) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    have hh : (flat p i).natAbs ≤ R := Free.coord_bound hp i
    omega
  have h := card_le_card hs
  rw [card_image_of_injective _ flat_inj,Fintype.card_piFinset,prod_const,card_univ,dimension] at h
  exact h.trans (Nat.pow_le_pow_left hc _)

def widthBits (A m V g r : ℕ) :=
  Nat.clog 2 (2*(rad A m V+1))*((2*g+1)*m)+r*g

def Small (r : ℕ) := ∀ j, (l.weight j).natAbs ≤ 2^r

theorem allowance (hr : Small l r) :
    ∑ y ∈ Free.space A V g d, (side l w x y).natAbs ≤ (2*1)^widthBits A m V g r := by
  trans (Free.space A V g d).card * (2^r)^g
  · rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun y _ => ?_
    unfold side
    split
    · rw [factorAt,Int.natAbs_prod]
      simpa using prod_le_prod (s := (univ : Finset (Fin g))) fun i _ =>
        hr (index (cutoff A m) (y.1 i))
    · simp
  rw [mul_one,widthBits,pow_add,pow_mul 2 r g,pow_mul 2]
  exact Nat.mul_le_mul_right _ ((card d).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2*(rad A m V+1))) _))

theorem axis_bound (hr : Small l r) (i : Fin (g+1)) (j : ℕ) :
    ‖(axes l V g i).weight j‖ ≤ (2:ℝ)^r := by
  cases i using Fin.cases
  · simp only [axes,Fin.cons_zero,norm_one]
    exact one_le_pow₀ (by norm_num)
  · simp only [axes,Fin.cons_succ,Complex.norm_intCast]
    have hh := hr ⟨min j (cutoff A m),by omega⟩
    exact_mod_cast (show |l.weight ⟨min j (cutoff A m),by omega⟩| ≤ (2:ℤ)^r by
      simpa using (Int.ofNat_le.mpr hh))

def oscillation (P : Point m g → ℤ) (ζ : ℂ) (h : ℕ) (y : Point m g) := (ζ^P y)^h

theorem phase_error {p : ℕ} (hr : Small l r) (P : Point m g → ℤ) {ζ : ℂ}
    (hz : ‖ζ‖ = 1) (h : ℕ)
    (s : Damping.Data (axes l V g) w p (massBits A m V g) r)
    (hv : Damping.valid (axes l V g) norms (oscillation P ζ h) w x p (massBits A m V g) r s) :
    ‖Damping.evaluate (axes l V g) w p (massBits A m V g) r s -
      Weighted.phase (Free.space A V g d) (side l w x) P ζ h‖ ≤ 1/(2:ℝ)^(p+4) := by
  have hm := mass_bound l V (oscillation P ζ h) (fun y => by simp [oscillation,norm_zpow,hz])
  have he := Damping.evaluate_error _ _ _ _ _ (Nat.succ_pos _) (fun i j _ => axis_bound l hr i j)
    hm.1 hm.2 hv
  rw [damped_grid l d] at he
  simpa [Weighted.phase,side,oscillation,ite_mul,apply_ite] using he

variable {I : Type} [Fintype I] {ℓ : ℕ} [Fact ℓ.Prime]

theorem decode (hr : Small l r) (b : I → ZMod ℓ) (hb : ∀ i, b i ≠ 0)
    (e : Point m g → I → ℤ)
    (T : Responses) (t : ℕ)
    (s : ℕ → Damping.Data (axes l V g) w (phaseBits ℓ 1 (widthBits A m V g r))
      (massBits A m V g) r)
    (roots : ∀ h < ℓ-1, ∀ j < ℓ-1,
      (negative ℓ h j).Accurate (rootBits ℓ 1 (widthBits A m V g r)) (T.roots h j))
    (valid : ∀ h < ℓ-1, Damping.valid (axes l V g) norms
      (oscillation (Weighted.logPhase b e) (ExactNode.root ℓ) h) w x
      (phaseBits ℓ 1 (widthBits A m V g r)) (massBits A m V g) r (s h))
    (approx : ∀ h < ℓ-1, ‖T.right t h - Damping.evaluate (axes l V g) w
      (phaseBits ℓ 1 (widthBits A m V g r)) (massBits A m V g) r (s h)‖ ≤
      1/(2:ℝ)^(phaseBits ℓ 1 (widthBits A m V g r)+1)) :
    T.decode (generator ℓ) (rootBits ℓ 1 (widthBits A m V g r)+2) t =
      ∑ y ∈ Free.space A V g d, (side l w x y:ZMod ℓ)*∏ i, b i ^ e y i := by
  have hp := (Fact.out : ℓ.Prime).one_lt
  refine Weighted.decode _ _ b e hb (allowance l d w x hr) _ _ _ ?_ ?_
  · intro h hh
    apply Fourier.weight_error (h := h) (Nat.sub_le ℓ 1)
    · intro j _
      unfold Fourier.representatives
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (generator ℓ ^ j).val_lt.le
    · intro j hj
      rw [← negative_total hp]
      exact roots h hh j hj
  · intro h hh
    have hz := (ExactNode.root_primitive ℓ).norm'_eq_one (Nat.sub_pos_of_lt hp).ne'
    have he := phase_error l d w x hr _ hz h _ (valid h hh)
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (approx h hh) he).trans ?_)
    unfold phaseBits Fourier.tolerance
    rw [pow_add,pow_add]
    field_simp
    norm_num
end ECSolve.ShortBox.Lifted.Grid
