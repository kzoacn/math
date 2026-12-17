import ECSolve.Lifted

/-!
# Choosing the correct branch using its value on the nodal fibre

All net entries at degree zero are independent of the higher coefficients
of a marked path. A prescribed ordinate satisfying the equation therefore
agrees at every order once its constant term is the nodal one.
-/

noncomputable section
namespace ECSolve.Chart

open PowerSeries ECIdentity ECIdentity.TateAddition ECIdentity.Uniqueness
  ECIdentity.Scales ECIdentity.NodalDet

variable {ι K : Type*} [Field K] {z : ι → K} {o : ι}

def flat (z : ι → K) (o : ι) : Path z o where
  a := C (a₀ (z o))
  r := C (r₀ (z o))
  s := C (s₀ (z o))
  ξ i := C (nodalX (z i)-nodalX (z o))
  ha := constantCoeff_C _
  hr := constantCoeff_C _
  hs := constantCoeff_C _
  hξ _ := constantCoeff_C _
  origin := by rw [sub_self,map_zero]

variable [Fintype ι] [LinearOrder ι] (h : Seeds z o)

def y₀ {i : ι} (hi : i ≠ o) := constantCoeff ((flat z o).ordinate h hi)

namespace Path
variable (P Q : Path z o)

theorem same_net (v : ι → ℤ) :
    constantCoeff (P.net h v) = constantCoeff (Q.net h v) := by
  have hg : unitMap constantCoeff (P.main h).g = unitMap constantCoeff (Q.main h).g := by
    apply Units.ext
    rw [unitMap_val,unitMap_val,Model.hg,Model.hg]
  have hu : unitMap constantCoeff ∘ P.arg h = unitMap constantCoeff ∘ Q.arg h := by
    funext j
    apply Units.ext
    simp only [Function.comp_apply,unitMap_val,arg_start]
  have hx : unitMap constantCoeff ∘ P.single h = unitMap constantCoeff ∘ Q.single h := by
    funext j
    apply Units.ext
    simp only [Function.comp_apply,unitMap_val,single_start]
  have hy : (fun i => unitMap constantCoeff ∘ P.pair h i) =
      (fun i => unitMap constantCoeff ∘ Q.pair h i) := by
    funext i j
    apply Units.ext
    simp only [Function.comp_apply,unitMap_val,pair_start]
  simp only [net,seriesNet,value,map_mul,theta_constant (P.main h).ht,
    theta_constant (Q.main h).ht,← unitMap_val,scale_map,argument_map,hg,hu,hx,hy]

theorem start_ordinate {i : ι} (hi : i ≠ o) :
    constantCoeff (P.ordinate h hi) = y₀ h hi := by
  have step (A : Path z o) :
      constantCoeff (A.net h (axis i+axis o+axis o)) *
        (nodalX (z i)-nodalX (z o))^2 = a₀ (z o)*constantCoeff (A.ordinate h hi) := by
    have he := congrArg constantCoeff (A.mark h hi).plus_two
    change constantCoeff (A.net h (axis i+axis o+axis o) * A.ξ i ^ 2) =
      constantCoeff (A.a * A.ordinate h hi) at he
    rwa [map_mul,map_pow,A.hξ,map_mul,A.ha] at he
  apply mul_left_cancel₀ h.anchor.a_ne
  rw [← step P, y₀, ← step (flat z o), P.same_net h (flat z o)]

theorem specified {i : ι} (hi : i ≠ o) (y : K⟦X⟧) (hstart : constantCoeff y = y₀ h hi)
    (he : cubic P.a P.r P.s (P.ξ i) y = 0) :
    (P.frame h).Mark (axis i) (P.ξ i) y := by
  have hy : P.ordinate h hi = y := by
    apply cubic_unique (P.equation h hi) he
    have hh := P.start_regular h hi
    intro hz
    have ht := congrArg constantCoeff hz
    rw [map_add,map_add,map_add,map_mul,P.hr,P.ha,hstart,← P.start_ordinate h hi,map_zero] at ht
    apply hh
    linear_combination ht
  rw [← hy]
  exact P.mark h hi

end Path

theorem nodal_equation {i : ι} (hi : i ≠ o) :
    cubic (a₀ (z o)) (r₀ (z o)) (s₀ (z o)) (nodalX (z i)-nodalX (z o)) (y₀ h hi) = 0 := by
  have h₁ := congrArg constantCoeff ((flat z o).equation h hi)
  simp only [cubic,map_sub,map_add,map_mul,map_pow,map_zero,Path.ha,Path.hr,Path.hs,Path.hξ] at h₁
  exact h₁

end ECSolve.Chart
