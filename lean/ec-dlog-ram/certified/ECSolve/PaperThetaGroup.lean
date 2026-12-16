import ECSolve.PaperJacobi

/-! Even-quotient Euclidean descent for the theta subgroup. -/
noncomputable section
namespace ECSolve.Jacobi
open Complex

def phase (a c : ℤ) : ℂ :=
  if c % 2 = 0 then (if a % 4 = 1 then 1 else -1)
  else (if c % 4 = 1 then -I else I)

theorem phase_step (a c k : ℤ) (h : a%2 ≠ c%2) :
    phase a c = -I * phase c (2*k*c-a) := by
  have hh : (2*k*c-a)%2 = (-a)%2 := by rw [mul_assoc]; omega
  by_cases hc : c%2 = 0
  · have hm : (2*k*c-a)%4 = (-a)%4 := by
      obtain ⟨b,hb⟩ : ∃ b, c = 2*b := ⟨c/2,by omega⟩
      rw [hb,show 2*k*(2*b) = 4*(k*b) by ring]
      omega
    simp only [phase,hh,hm]
    split_ifs <;> first | omega | norm_num [I_mul_I]
  · simp only [phase,hh]
    split_ifs <;> first | omega | ring

theorem shorten (a c : ℤ) (hc : c ≠ 0) (h : a%2 ≠ c%2) :
    ∃ k : ℤ, (2*k*c-a).natAbs < c.natAbs := by
  let k := (a+|c|)/(2*c)
  refine ⟨k,?_⟩
  have hn : 2*c ≠ 0 := by omega
  have he : 2*k*c = 2*c*((a+|c|)/(2*c)) := by unfold k; ring
  have ht := Int.emod_add_mul_ediv (a+|c|) (2*c)
  have hu := Int.emod_lt_abs (a+|c|) hn
  have hl := Int.emod_nonneg (a+|c|) hn
  have hp : (2*k*c)%2 = 0 := by rw [mul_assoc]; omega
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at hu
  rcases le_total c 0 with h1|h1
  · rw [abs_of_nonpos h1] at ht hu hl he
    omega
  · rw [abs_of_nonneg h1] at ht hu hl he
    omega

def frac (a b c d : ℤ) (t : ℂ) := (a*t+b)/(c*t+d)

def Regular (t : ℂ) := ∀ c d : ℤ, c ≠ 0 ∨ d ≠ 0 → c*t+d ≠ 0

theorem law (t : ℂ) (ht : Regular t) (s x y : ℂ) (a b c d : ℤ)
    (det : a*d-b*c = 1) (hp : a%2 ≠ c%2) (hq : a%2 = d%2) (hr : b%2 = c%2) :
    pair s x y (frac a b c d t) =
      phase a c * (c*t+d) * pair s (a*x+c*y) (b*x+d*y) t := by
  induction c using WellFounded.induction (measure Int.natAbs).wf generalizing a b d x y with
  | h c ih =>
    by_cases hc : c = 0
    · subst c
      simp only [mul_zero,sub_zero] at det
      have he : (a = 1 ∧ d = 1) ∨ (a = -1 ∧ d = -1) := by
        have ha : a ∣ 1 := ⟨d,det.symm⟩
        obtain ⟨u,rfl⟩ := isUnit_of_dvd_one ha
        rcases Int.units_eq_one_or u with rfl|rfl <;> norm_num at det ⊢ <;> omega
      obtain ⟨k,rfl⟩ : ∃ k, b = 2*k := ⟨b/2,by omega⟩
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · norm_num [frac,phase,pair_trans,add_comm]
      · have he : frac (-1) (2*k) 0 (-1) t = t+2*(-k:ℤ) := by
          norm_num [frac]; ring
        rw [he,pair_trans]
        norm_num [phase]
        rw [show 2*(k:ℂ)*x + -y = -(y + 2*(-(k:ℂ))*x) by ring,pair_even]
        ring_nf
    obtain ⟨k,hk⟩ := shorten a c hc hp
    let u := 2*k*c-a
    let v := 2*k*d-b
    have hdet : c*v-d*u = 1 := by unfold u v; linarith
    have hu : u%2 = a%2 := by unfold u; rw [mul_assoc]; omega
    have hv : v%2 = b%2 := by unfold v; rw [mul_assoc]; omega
    have hd : (u:ℂ)*t+v ≠ 0 := ht u v (by
      by_contra! he
      simp [he.1,he.2] at hdet)
    have hn := ht c d (Or.inl hc)
    have he : frac a b c d t = -1/frac c d u v t + 2*k := by
      unfold frac
      rw [div_div_eq_mul_div,div_eq_iff hn,add_mul,div_mul_cancel₀ _ hn]
      unfold u v
      push_cast
      ring
    rw [he,pair_trans,pair_invert _ _ _ (frac c d u v t) (div_ne_zero hn hd),
      ih u hk (y+2*k*x) (-x) c d v hdet (by omega) (by omega) (by omega),
      phase_step a c k hp]
    have h₁ : (c:ℂ)*(y+2*k*x) + u*(-x) = a*x+c*y := by unfold u; push_cast; ring
    have h₂ : (d:ℂ)*(y+2*k*x) + v*(-x) = b*x+d*y := by unfold v; push_cast; ring
    rw [h₁,h₂]
    change -I * (((c:ℂ)*t+d)/(u*t+v)) * (phase c u * (u*t+v) * _) = -I * phase c u * _ * _
    have hd2 : t*(u:ℂ)+v ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd]

end ECSolve.Jacobi
