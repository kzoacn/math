import ECSolve.PaperGridWindow

namespace ECSolve.Damping
variable {h : ℕ} (v : Fin h → Axis)

def aggregateSize (p b r : ℕ) :=
  p + 4 + Nat.clog 2 (∏ i, (v i).period h) +
    (b + weightBits v (precision h p b r) r)

@[csimp] theorem aggregateBits_fast : @aggregateBits = @aggregateSize := by
  funext h v p b r
  rw [aggregateBits,aggregateSize,frequency_count]

def fastSum (a : Fin h → ℕ → ℚ) (p b r : ℕ) (s : Frequency v → ℚ × ℚ) :=
  let k := aggregateSize v p b r
  ∑ i, times (rationalWeight v a (precision h p b r) r k i) (s i)

@[csimp] theorem aggregate_fast : @aggregate = @fastSum := by
  funext h v a p b r s
  rw [aggregate,fastSum,aggregateBits_fast]

end ECSolve.Damping

namespace ECSolve.FineDigits.SphereGrid
open ShortBox Lifted Grid Scalar ECIdentity Gaussian.Gram BinaryEC.Duplication

def rootPair (ℓ h j p : ℕ) :=
  numerators (p-1) (evalAtom p 0 ((h:ℚ)/(ℓ-1:ℕ)*(-(j:ℚ))))

theorem rootPair_valid {ℓ p : ℕ} (hℓ : 1 < ℓ) (hp : 0 < p) (h j : ℕ) :
    (negative ℓ h j).Accurate p (rootPair ℓ h j p) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let q := (h:ℚ)/(ℓ-1:ℕ)*(-(j:ℚ))
  have he : ((ExactNode.root ℓ ^ j)⁻¹) ^ h = decay 0 * wave q := by
    have hx := root_phase ℓ h (-(j:ℤ))
    simpa [q,Window.factor] using hx
  rw [Phase.Accurate,negative_total hℓ,he]
  change ‖dyadic (p+3) (numerators p (evalAtom (p+1) 0 q)) - _‖ ≤ _
  rw [numerator_eq]
  have ha := evalAtom_error (p+1) 0 q le_rfl
  rw [Rat.cast_zero] at ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (round_error p _) ha).trans ?_)
  rw [show p+2=p+1+1 by omega,pow_succ (2:ℝ) (p+1)]
  exact le_of_eq (by field_simp; ring)

end ECSolve.FineDigits.SphereGrid
