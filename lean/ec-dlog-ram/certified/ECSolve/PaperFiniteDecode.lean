import ECSolve.PaperFiniteLift

/-! Recover a node from coefficients known modulo D·p. The decoder
uses Euclidean division before entering the field, including when D is
zero in that field. -/
namespace ECSolve.ShortBox.Lifted
open Finset Polynomial

theorem decode (K : Type) [Field K] {p D : ℕ} [CharP K p]
    (hD : 0 < D) (r a : ℤ) (h : r ≡ (D:ℤ)*a [ZMOD (D:ℤ)*p]) :
    ((r / (D:ℤ) : ℤ):K) = (a:K) := by
  have hd : (D:ℤ) ∣ r := by
    have hh := dvd_trans (dvd_mul_right (D:ℤ) (p:ℤ)) h.dvd
    simpa using dvd_sub (dvd_mul_right (D:ℤ) a) hh
  have he : r / (D:ℤ) ≡ a [ZMOD (p:ℤ)] := by
    apply Int.ModEq.mul_left_cancel' (show (D:ℤ) ≠ 0 by omega)
    rwa [Int.mul_ediv_cancel' hd]
  have hn := (CharP.intCast_eq_zero_iff K p _).mpr he.dvd
  rw [Int.cast_sub,sub_eq_zero] at hn
  exact hn.symm

def readNode {K : Type} [Field K] (t : K) (D N : ℕ) (r : ℕ → ℤ) : K :=
  ∑ j ∈ range N, ((r j / (D:ℤ) : ℤ):K) * t^j

theorem readNode_correct {K : Type} [Field K] {p : ℕ} [CharP K p]
    {A : ℕ} {X : Type} (P : Plan A X) (s : Finset X) (v : X → ℤ[X])
    (t : K) (r : ℕ → ℤ) (N : ℕ) (hn : (∑ x ∈ s, v x).natDegree < N)
    (hr : ∀ j < N, r j ≡ (∑ x ∈ s, expand P x (v x)).coeff j
      [ZMOD (factor P:ℤ)*p]) :
    readNode t (factor P) N r = ∑ x ∈ s, eval₂RingHom (Int.castRingHom K) t (v x) := by
  let φ := eval₂RingHom (Int.castRingHom K) t
  let w := ∑ x ∈ s, v x
  have hread (j) (hj : j < N) : ((r j / (factor P:ℤ) : ℤ):K) = (w.coeff j:K) := by
    apply decode K (p := p) (factor_pos P)
    have h := hr j hj
    simp_rw [expand_eq] at h
    rw [← mul_sum,coeff_C_mul] at h
    exact h
  rw [← map_sum]
  calc
    _ = ∑ j ∈ range N, φ (C (w.coeff j)*Polynomial.X^j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hread j (mem_range.mp hj)]
      change _ = eval₂ (Int.castRingHom K) t (C (w.coeff j)*Polynomial.X^j)
      rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]; rfl
    _ = _ := by
      rw [← map_sum]
      exact congrArg φ (w.as_sum_range_C_mul_X_pow' hn).symm

-- Characteristic two with a nonunit denominator and signed coefficients.
#guard readNode (1 : ZMod 2) 6 2 (fun j => if j = 0 then -18 else 12) == 1

end ECSolve.ShortBox.Lifted
