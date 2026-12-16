import ECSolve.PaperFineDigits

/-! Balanced digit isolation for the scalar sphere in §3.2. -/
namespace ECSolve.FineDigits.Sphere
open Finset ECIdentity.Digits
variable {a B : ℕ}

def value (B : ℕ) (x : Fin a → ℤ) := ∑ i, x i * (B:ℤ)^i.val
def energy (x : Fin a → ℤ) := ∑ i, x i ^ 2
def balanced (B : ℕ) (x : Fin a → ℤ) := ∀ i, 2*|x i| ≤ (B:ℤ)-1

theorem step (b x y s t : ℤ) (hb : 1 ≤ b) (hx : 2*|x| ≤ b-1)
    (hy : y-x = b*t-s) :
    (b-1)*t^2 + |t-s| ≤ y^2-x^2 + (b-1)*s^2 := by
  have ha (v : ℤ) : |v| ≤ v^2 := by simpa only [Int.natCast_natAbs] using Int.natAbs_le_self_sq v
  have hu : |y-x| ≤ (b-1)*|t| + |t-s| := by
    rw [hy,show b*t-s = (b-1)*t+(t-s) by ring]
    simpa only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb)] using abs_add_le ((b-1)*t) (t-s)
  have hv : -(b-1)*|y-x| ≤ 2*x*(y-x) := by
    have h := neg_abs_le (2*x*(y-x))
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at h
    nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (y-x))]
  linarith [congrArg (fun u : ℤ => u^2) hy, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left (ha t) (sq_nonneg (b-1)),
    mul_le_mul_of_nonneg_left (ha (t-s)) (by omega : 0 ≤ b)]

theorem value_step (x : Fin (a+1) → ℤ) :
    value B x = x 0 + value B (fun i : Fin a => x i.succ) * B := by
  rw [value,Fin.sum_univ_succ,value,sum_mul]
  simp [pow_succ,mul_assoc]

theorem gap (hb : 0 < B) (x y : Fin a → ℤ) (hx : balanced B x) :
    let s := value B x - value B y
    |s| ≤ energy y - energy x + ((B:ℤ)-1)*s^2 ∧
      (s = 0 → energy y ≤ energy x → x = y) := by
  induction a with
  | zero => simp [value,energy,Subsingleton.elim x y]
  | succ a ih =>
    let X := fun i : Fin a => x i.succ
    let Y := fun i : Fin a => y i.succ
    let t := value B X - value B Y
    intro s
    have h : y 0 - x 0 = B*t-s := by
      unfold s t X Y
      rw [value_step x,value_step y]
      ring
    have h₀ := step B (x 0) (y 0) s t (by omega) (hx 0) h
    obtain ⟨h₁,h₂⟩ := ih X Y (fun i => hx i.succ)
    change |t| ≤ energy Y - energy X + ((B:ℤ)-1)*t^2 at h₁
    have he (z : Fin (a+1) → ℤ) :
        energy z = z 0^2 + energy (fun i : Fin a => z i.succ) := Fin.sum_univ_succ _
    have hg : |t| + |t-s| ≤ energy y - energy x + ((B:ℤ)-1)*s^2 := by
      rw [he y,he x]
      unfold X Y at h₁
      linarith
    refine ⟨le_trans ?_ hg,?_⟩
    · have hh := abs_add_le t (-(t-s))
      rwa [show t + -(t-s) = s by ring,abs_neg] at hh
    · intro hs hle
      rw [hs,sub_zero] at hg
      have ht : t = 0 := by nlinarith [abs_nonneg t,le_abs_self t,neg_le_abs t]
      rw [ht,hs] at h
      have hxy : x 0 = y 0 := by linarith
      rw [he y,he x,hxy] at hle
      have ht' : X = Y := h₂ ht (le_of_add_le_add_left hle)
      exact funext fun i => Fin.cases hxy (fun j => congrFun ht' j) i

theorem isolated (hb : 0 < B) (x y : Fin a → ℤ) (hx : balanced B x)
    (hv : value B x = value B y) (he : energy y ≤ energy x) : x = y :=
  (gap hb x y hx).2 (sub_eq_zero.mpr hv) he

end ECSolve.FineDigits.Sphere
