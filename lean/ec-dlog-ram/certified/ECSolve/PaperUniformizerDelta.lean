import ECSolve.PaperUniformizer

/-! The reduced discriminant on the marked chart. The nodal identity
is over any commutative ring, in particular over truncated series and
in characteristics two and three. -/
namespace ECSolve.Uniformizer
variable {R : Type*} [CommRing R]

def delta (a r s : R) :=
  -(r^2+4*s)^2*s - 8*r^3*a - 27*a^2 + 9*(r^2+4*s)*r*a

theorem delta_map {S : Type*} [CommRing S] (f : R →+* S) (a r s : R) :
    f (delta a r s) = delta (f a) (f r) (f s) := by simp [delta,map_ofNat]

theorem delta_scale (a r s u : R) :
    delta (a*u^3) (r*u) (s*u^2) = delta a r s * u^6 := by
  unfold delta
  ring

theorem nodal (z g : R) :
    delta (g^3*z*(1+z)^4) (g*(1+4*z+z^2)) (g^2*z*(1+z+z^2)) = 0 := by
  unfold delta
  ring

theorem vanish (a r s z g : R)
    (hz : IsUnit z) (hg : IsUnit g) (hm : IsUnit (1-z)) (hp : IsUnit (1+z))
    (hs : IsUnit s)
    (h₂ : g^3*z*(1-z^2) = a*(1-z)^4)
    (h₃ : g^8*z^3*(1-z^3) = s*a^2*(1-z)^9)
    (h₄ : g^15*z^6*(1-z^4) = a^4*(r*s-a)*(1-z)^16) :
    delta a r s = 0 := by
  have ha : a*(1-z)^3 = g^3*z*(1+z) := by
    apply hm.mul_right_cancel
    calc
      _ = a*(1-z)^4 := by ring
      _ = _ := h₂.symm
      _ = _ := by ring
  have hS : s*((1-z)*(1+z))^2 = g^2*z*(1+z+z^2) := by
    apply (((hg.pow 6).mul (hz.pow 2)).mul hm).mul_right_cancel
    calc
      _ = s*(g^3*z*(1+z))^2*(1-z)^3 := by ring
      _ = s*a^2*(1-z)^9 := by rw [← ha]; ring
      _ = _ := h₃.symm
      _ = _ := by ring
  have hT : (r*s-a)*((1-z)*(1+z))^3 = g^3*z^2*(1+z^2) := by
    apply ((((hg.pow 12).mul (hz.pow 4)).mul hm).mul hp).mul_right_cancel
    calc
      _ = (g^3*z*(1+z))^4*(r*s-a)*(1-z)^4 := by ring
      _ = a^4*(r*s-a)*(1-z)^16 := by rw [← ha]; ring
      _ = _ := h₄.symm
      _ = _ := by ring
  let u := (1-z)*(1+z)
  have hA : a*u^3 = g^3*z*(1+z)^4 := by
    rw [show a*u^3 = a*(1-z)^3*(1+z)^3 by unfold u; ring,ha]
    ring
  have hu := hm.mul hp
  have hR : r*u = g*(1+4*z+z^2) := by
    apply (hs.mul (hu.pow 2)).mul_right_cancel
    calc
      _ = (r*s-a)*u^3 + a*u^3 := by ring
      _ = _ := by rw [hA,hT,hS]; ring
  apply (hu.pow 6).mul_right_cancel
  rw [← delta_scale,zero_mul,hS,hA,hR]
  exact nodal z g

end ECSolve.Uniformizer

namespace ECSolve.Uniformizer
open ECIdentity ECIdentity.TateAddition ECIdentity.Uniqueness PowerSeries
variable {K ι : Type*} [Field K] {M : ℕ} {t : K⟦X⟧}

theorem nodal_theta (ht : constantCoeff t = 0) (hz : cut K M t = 0)
    (x : K⟦X⟧ˣ) : cut K M (thetaSeries t x) = 1-cut K M x.val := by
  rw [cut_theta ht,hz,th_eq,reg_eq (by simp)]
  simp [Boxes.shiftedEuler,Boxes.euler]

theorem delta_cut {z : ι → K} {o : ι} (P : Chart.Path z o) (h : Chart.Seeds z o)
    (ht : cut K M (P.main h).t = 0) : cut K M (delta P.a P.r P.s) = 0 := by
  let D := P.main h
  have hm : IsUnit (1-D.U.val) := by
    rw [isUnit_iff_constantCoeff,map_sub,map_one,D.hu,isUnit_iff_ne_zero]
    exact h.unit o
  have hp : IsUnit (1+D.U.val) := by
    rw [isUnit_iff_constantCoeff,map_add,map_one,D.hu,isUnit_iff_ne_zero]
    exact h.neg o
  have hh (i : Fin 3) := congrArg (cut K M) (D.value i)
  change cut K M D.t = 0 at ht
  simp only [map_mul,map_pow,nodal_theta D.ht ht,Units.val_pow_eq_pow_val] at hh
  have hm' := hm.map (cut K M)
  have hp' := hp.map (cut K M)
  rw [map_sub,map_one] at hm'
  rw [map_add,map_one] at hp'
  rw [delta_map]
  apply vanish _ _ _ _ _ (D.U.isUnit.map (cut K M)) (D.g.isUnit.map (cut K M))
    hm' hp' ((P.unit_s h).map (cut K M))
  · have h₂ := hh 0
    simpa [Chart.entries,Chart.choose] using h₂
  · have h₃ := hh 1
    simpa [Chart.entries,Chart.choose] using h₃
  · have h₄ := hh 2
    simpa [Chart.entries,Chart.choose] using h₄

end ECSolve.Uniformizer
