import ECSolve.Axis
import ECSolve.Section
import ECIdentity.NodalDet

/-!
# Lifting an arbitrary list of marked abscissae on a common curve

A single three-parameter system fixes the anchor. After that, each
additional point is lifted independently over exactly the same theta
parameter. The two possible signs may be distinguished at degree zero.
-/

noncomputable section
namespace ECSolve.Chart

open PowerSeries ECIdentity ECIdentity.TateAddition ECIdentity.TateParameter
  ECIdentity.NodalDet ECIdentity.Uniqueness

variable {ι K : Type*} [Field K] {z : ι → K} {o : ι}

structure Seeds (z : ι → K) (o : ι) : Prop where
  anchor : Seed (z o)
  live : ∀ i, z i ≠ 0
  unit : ∀ i, 1-z i ≠ 0
  neg : ∀ i, 1+z i ≠ 0
  sep : ∀ i j, i ≠ j → nodalX (z i) ≠ nodalX (z j)

theorem initial_two {x : K} (hx : x ≠ 0) (h₁ : 1-x ≠ 0) (h₂ : x+1 ≠ 0) :
    initial x 2 ≠ 0 := by
  have h : 1-x^2 ≠ 0 := by rw [show 1-x^2 = (1-x)*(x+1) by ring]; exact mul_ne_zero h₁ h₂
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) h) (pow_ne_zero _ h₁)

theorem Seed.initial_three {x : K} (h : Seed x) : initial x 3 ≠ 0 := by
  have he : 1-x^3 ≠ 0 := by
    rw [show 1-x^3 = (1-x)*(x^2+x+1) by ring]
    exact mul_ne_zero h.unit h.third
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h.live) he) (pow_ne_zero _ h.unit)

def a₀ (x : K) := initial x 2
def s₀ (x : K) := initial x 3 / a₀ x ^ 2
def r₀ (x : K) := (initial x 4 + a₀ x ^ 5) / (a₀ x ^ 2 * initial x 3)

theorem Seed.a_ne {x : K} (h : Seed x) : a₀ x ≠ 0 := initial_two h.live h.unit h.second

theorem Seed.s_ne {x : K} (h : Seed x) : s₀ x ≠ 0 :=
  div_ne_zero h.initial_three (pow_ne_zero 2 h.a_ne)

def entries {R : Type*} [CommRing R] (a r s : R) : Triple R :=
  ![a,s*a^2,a^4*(r*s-a)]

structure Path (z : ι → K) (o : ι) where
  a : K⟦X⟧
  r : K⟦X⟧
  s : K⟦X⟧
  ξ : ι → K⟦X⟧
  ha : constantCoeff a = a₀ (z o)
  hr : constantCoeff r = r₀ (z o)
  hs : constantCoeff s = s₀ (z o)
  hξ : ∀ i, constantCoeff (ξ i) = nodalX (z i) - nodalX (z o)
  origin : ξ o = 0

namespace Path
variable (P : Path z o) (h : Seeds z o)

theorem entries_start (hz : Seed (z o)) (i : Fin 3) :
    constantCoeff (entries P.a P.r P.s i) = initial (z o) (i.val+2) := by
  have ha := hz.a_ne
  have hb := hz.initial_three
  fin_cases i
  · exact P.ha
  · change constantCoeff (P.s*P.a^2) = initial (z o) 3
    rw [map_mul,map_pow,P.hs,P.ha,s₀,div_mul_cancel₀ _ (pow_ne_zero 2 ha)]
  · change constantCoeff (P.a^4*(P.r*P.s-P.a)) = initial (z o) 4
    rw [map_mul,map_pow,map_sub,map_mul,P.hs,P.hr,P.ha,s₀,r₀]
    field_simp
    ring

def main := parameters h.anchor _ (P.entries_start h.anchor)

theorem unit_a (h : Seeds z o) : IsUnit P.a :=
  isUnit_iff_constantCoeff.mpr (by rw [P.ha]; exact isUnit_iff_ne_zero.mpr h.anchor.a_ne)

theorem unit_s (h : Seeds z o) : IsUnit P.s :=
  isUnit_iff_constantCoeff.mpr (by rw [P.hs]; exact isUnit_iff_ne_zero.mpr h.anchor.s_ne)

end Path

namespace Model

variable {x : K} {b : Triple K⟦X⟧} (D : Model x b) (hx : Seed x)

def lam : K⟦X⟧ˣ := unit (lambdaSeries D.t)

theorem lam_eq : D.lam.val = lambdaSeries D.t := unit_ok one_ne_zero (lambda_constant D.ht)

def γ : K⟦X⟧ˣ := D.g * D.lam⁻¹

theorem scale : D.g.val = D.γ.val * lambdaSeries D.t := by
  rw [γ,Units.val_mul,mul_assoc,← D.lam_eq,Units.inv_mul,mul_one]

theorem γ_one : constantCoeff D.γ.val = 1 := by
  rw [γ,Units.val_mul,map_mul,D.hg,ThetaJet.const_inv,D.lam_eq,lambda_constant D.ht,inv_one,one_mul]

def home : K⟦X⟧ :=
  let d := unit (1-D.U.val)
  d⁻¹.val^2 * D.U.val + tailSeries D.t D.U

theorem home_X (hx : Seed x) : IsSeriesX D.t D.U D.home := by
  let d := unit (1-D.U.val)
  have hd : d.val = 1 - D.U.val := unit_ok hx.unit (by rw [map_sub,map_one,D.hu])
  change (1-D.U.val)^2 * (d⁻¹.val^2 * D.U.val + _ - _) = D.U.val
  rw [add_sub_cancel_right, ← mul_assoc, ← mul_pow, ← hd, Units.mul_inv, one_pow, one_mul]

theorem home_start (hx : Seed x) : constantCoeff D.home = nodalX x := by
  have h := nodal_abscissa (D.home_X hx)
  rw [D.hu] at h
  rw [nodalX,eq_div_iff (pow_ne_zero 2 hx.unit),mul_comm,h]

end Model

namespace Path
variable (P : Path z o) (h : Seeds z o)

def target (i : ι) := (P.main h).home + (P.main h).γ⁻¹.val^2 * P.ξ i

theorem target_start (i : ι) : constantCoeff (P.target h i) = nodalX (z i) := by
  rw [target,map_add,map_mul,map_pow,ThetaJet.const_inv,Model.γ_one,inv_one,one_pow,
    one_mul,Model.home_start _ h.anchor,P.hξ]
  ring

theorem unique (i : ι) :
    ∃! u : K⟦X⟧ˣ, constantCoeff u.val = z i ∧ IsSeriesX (P.main h).t u (P.target h i) := by
  refine exists_unique_parameter (P.main h).ht (P.target h i) (Units.mk0 (z i) (h.live i))
    ?_ (isUnit_iff_ne_zero.mpr (h.neg i))
  change (1-z i)^2 * constantCoeff (P.target h i) = z i
  rw [P.target_start,nodalX,mul_div_cancel₀ _ (pow_ne_zero _ (h.unit i))]

def arg (i : ι) : K⟦X⟧ˣ := Classical.choose (P.unique h i).exists

theorem arg_start (i : ι) : constantCoeff (P.arg h i).val = z i :=
  (Classical.choose_spec (P.unique h i).exists).1

theorem arg_X (i : ι) : IsSeriesX (P.main h).t (P.arg h i) (P.target h i) :=
  (Classical.choose_spec (P.unique h i).exists).2

theorem at_anchor : P.arg h o = (P.main h).U := by
  apply (P.unique h o).unique (Classical.choose_spec (P.unique h o).exists)
  refine ⟨(P.main h).hu,?_⟩
  rw [target,P.origin,mul_zero,add_zero]
  exact (P.main h).home_X h.anchor

theorem relative (i : ι) :
    (P.main h).γ.val^2 * (P.target h i - P.target h o) = P.ξ i := by
  rw [target,target,P.origin,mul_zero,add_zero,add_sub_cancel_left,← mul_assoc,← mul_pow,
    Units.mul_inv,one_pow,one_mul]

def single (i : ι) : K⟦X⟧ˣ := unit (thetaSeries (P.main h).t (P.arg h i))

theorem single_eq (i : ι) : (P.single h i).val = thetaSeries (P.main h).t (P.arg h i) :=
  unit_ok (h.unit i) (by rw [theta_constant (P.main h).ht,P.arg_start])

theorem single_start (i : ι) : constantCoeff (P.single h i).val = 1-z i := by
  rw [P.single_eq,theta_constant (P.main h).ht,P.arg_start]

end Path
end ECSolve.Chart
