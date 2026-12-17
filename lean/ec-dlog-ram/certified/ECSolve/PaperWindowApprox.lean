import ECSolve.PaperWindowAtom
import ECSolve.PaperDampingRational

namespace ECSolve.ShortBox.Window
open Finset Lifted Damping Gaussian.Gram
variable {m n : ℕ} (t : Tree m n) (e w : ℕ)

def coeffs : Fin (count n + 1) → ℕ → ℚ :=
  Fin.cons (fun _ => 1) (fun i => (tables t e i).weight)

theorem coeffs_eq (i : Fin (count n + 1)) (j : ℕ) :
    (coeffs t e i j:ℂ) = (axes t e w i).weight j := by
  cases i using Fin.cases <;> simp [coeffs,axes,Table.axis]

def coeffBits := Nat.clog 2 (univ.sup fun i =>
  (range (axes t e w i).width).sup fun j => (coeffs t e i j).num.natAbs)

theorem coeffs_le (i : Fin (count n + 1)) (j : ℕ) (hj : j < (axes t e w i).width) :
    ‖(axes t e w i).weight j‖ ≤ (2:ℝ)^coeffBits t e w := by
  rw [← coeffs_eq]
  let q := coeffs t e i j
  have hq : q.num.natAbs ≤ 2^coeffBits t e w := by
    unfold coeffBits
    refine le_trans ?_ (Nat.le_pow_clog (by decide : 1 < 2) _)
    exact le_trans (le_sup (f := fun j => (coeffs t e i j).num.natAbs) (mem_range.mpr hj))
      (le_sup (f := fun i => (range (axes t e w i).width).sup fun j =>
        (coeffs t e i j).num.natAbs) (mem_univ i))
  change ‖(q:ℂ)‖ ≤ _
  rw [Rat.cast_def,norm_div,Complex.norm_intCast,Complex.norm_natCast]
  refine (div_le_self (by positivity) (by exact_mod_cast q.den_pos)).trans ?_
  have hi := Int.ofNat_le.mpr hq
  rw [Int.natCast_natAbs] at hi
  exact_mod_cast hi

def approximate (p r : ℕ) (s : Frequency (axes t e w) → ℚ × ℚ) :=
  aggregate (axes t e w) (coeffs t e) p (bits t e w+r) (coeffBits t e w) s

variable {d : ℕ} {Z : Type} (u : Z → ℂ) (X Y : Z → Fin d → ℝ)
  (ε D : ℝ) (M : ℕ) (b : Fin d → Bool)

theorem approximate_error (t : Tree (d+d) n) (y : Vec (d+d) → Vec (d+d))
    (he : 0 ≤ ε) (hs : Summable fun z => ‖u z‖)
    (p r : ℕ) (hr : ∑' z, ‖u z‖ ≤ 2^r) (s : Frequency (axes t e w) → ℚ × ℚ)
    (ha : ∀ i, ‖toC (s i) - response (axes t e w)
      (damping (count n+1) p (bits t e w+r) (coeffBits t e w))
      (fun x => indices t e y x.1) (atom (n := n) u X Y ε D M b) i‖ ≤
      1/(2:ℝ)^aggregateBits (axes t e w) p (bits t e w+r) (coeffBits t e w)) :
    ‖toC (approximate t e w p r s) - exactSum (axes t e w) (indices t e y)
      (fun x => Endpoint.kernel u X Y ε D M b x.1)‖ ≤ 1/(2:ℝ)^(p+1) := by
  rw [← atom_sum u X Y ε D M b t e w y he hs]
  obtain ⟨h₁,h₂⟩ := atom_mass u X Y ε D M b t e w y he hs r hr
  exact aggregate_error _ _ _ _ (Nat.succ_pos _) (fun i j _ => coeffs_eq t e w i j)
    (coeffs_le t e w) h₁ h₂ s ha

def signedApprox (t : Tree m n) (e w p r k : ℕ) (s : Frequency (axes t e w) → ℚ × ℚ) :=
  times ((-1:ℚ)^k,0) (approximate t e w p r s)

open ECIdentity.ShortWindow

theorem signed_error (a c : Vec (d+d))
    (i : ((Expansion.expand (build ℂ (d+d) n e)).intervals a c).ι)
    (he : 0 ≤ ε) (hs : Summable fun z => ‖u z‖)
    (p r : ℕ) (hr : ∑' z, ‖u z‖ ≤ 2^r) :
    let t := compile n e i.2
    let y := start a c i.1
    ∀ s : Frequency (axes t e w) → ℚ × ℚ,
    (∀ j, ‖toC (s j) - response (axes t e w)
      (damping (count n+1) p (bits t e w+r) (coeffBits t e w))
      (fun x => indices t e y x.1) (atom (n := n) u X Y ε D M b) j‖ ≤
      1/(2:ℝ)^aggregateBits (axes t e w) p (bits t e w+r) (coeffBits t e w)) →
    ‖toC (signedApprox t e w p r i.1.card s) -
      Endpoint.contribution ((Expansion.expand (build ℂ (d+d) n e)).intervals a c)
        (Endpoint.kernel u X Y ε D M b) w i‖ ≤ 1/(2:ℝ)^p := by
  intro t y s ha
  have hsign : toC ((-1:ℚ)^i.1.card,0) = (-1:ℂ)^i.1.card := by
    rw [← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_pow]
    apply Complex.ext <;> simp only [toC,Complex.ofReal_re,Complex.ofReal_im,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Rat.cast_zero]
  rw [contribution,signedApprox,times_eq,hsign,← mul_sub,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,one_mul]
  exact (approximate_error e w u X Y ε D M b t y he hs p r hr s ha).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))

end ECSolve.ShortBox.Window
