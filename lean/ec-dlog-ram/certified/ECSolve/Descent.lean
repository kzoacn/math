import ECSolve.Connect
import ECSolve.Specialize
import ECSolve.Induction

/-!
# Descent from the formal path to the destination field

The constants at the five allowed pivots are 1, the anchor derivative,
1, 1 and minus the second abscissa. Thus the chosen rational path can
specialize every net entry, regardless of relations at the endpoint.
-/

noncomputable section
namespace ECSolve
open PowerSeries

variable {A K : Type*} [AddCommGroup A] [Field K]

namespace Frame
variable {F : Frame A K⟦X⟧} {d : A} {X₁ Y₁ : K⟦X⟧} {a r s x y : K}

theorem descent (h : F.Mark d X₁ Y₁) (ha : a ≠ 0) (hx : x ≠ 0)
    (ea : AtOne F.a a) (er : AtOne F.r r) (es : AtOne F.s s)
    (ex : AtOne X₁ x) (ey : AtOne Y₁ y) :
    Generation F.e d (fun v => Defined (F.W v)) where
  base k hl hr := by
    interval_cases k
    · rw [zero_zsmul,F.origin]; exact Defined.zero
    · rw [one_zsmul,F.one]; exact Defined.one
    · rw [show (2:ℤ) • F.e = F.e+F.e by abel,F.two]
      exact Defined.of_at ea
    · rw [show (3:ℤ) • F.e = F.e+F.e+F.e by abel,F.three]
      exact Defined.of_at (es.mul (ea.pow 2))
    · rw [show (4:ℤ) • F.e = F.e+F.e+F.e+F.e by abel,F.four]
      exact Defined.of_at ((ea.pow 4).mul ((er.mul es).sub ea))
  row k hl hr := by
    interval_cases k
    · rw [show d+(-2:ℤ) • F.e = d-F.e-F.e by abel, h.minus_two]
      exact Defined.of_at (ea.mul ((ey.neg.sub (er.mul ex)).sub ea))
    · rw [show d+(-1:ℤ) • F.e = d-F.e by abel,h.minus]
      exact Defined.of_at ex.neg
    · rw [zero_zsmul,add_zero,h.1];exact Defined.one
    · rw [one_zsmul,h.2.1];exact Defined.one
    · rw [show d+(2:ℤ) • F.e = d+F.e+F.e by abel]
      apply Defined.cancel (ex.pow 2) (pow_ne_zero 2 hx)
      rw [h.plus_two];exact Defined.of_at (ea.mul ey)
  flip v hv := by rw [F.odd]; exact hv.neg
  secant u v hp hu hu₁ hu₂ hv hv₁ hv₂ := by
    have ht : ∃ b, b ≠ 0 ∧ AtOne (F.W (u-v)) b := by
      rcases hp with hh|hh|hh|hh|hh
      · rw [hh,F.one];exact ⟨1,one_ne_zero,AtOne.one⟩
      · rw [hh,F.two];exact ⟨a,ha,ea⟩
      · rw [hh,h.1];exact ⟨1,one_ne_zero,AtOne.one⟩
      · rw [hh,h.2.1];exact ⟨1,one_ne_zero,AtOne.one⟩
      rw [hh,h.minus];exact ⟨-x,neg_ne_zero.mpr hx,ex.neg⟩
    obtain ⟨b,hb,hb'⟩ := ht
    apply Defined.cancel hb' hb
    rw [F.polar,X,X]
    exact (((hv₁.mul hv₂).neg).mul (hu.pow 2)).sub (((hu₁.mul hu₂).neg).mul (hv.pow 2))

end Frame

namespace Chart.Input
open ECIdentity.Uniqueness

theorem expand (v : Fin 2 → ℤ) : v = v 1 • second + v 0 • first := by
  funext i
  fin_cases i <;> simp [first,second,axis]

variable (B : Input K) {z : Fin 2 → K} (h : Seeds z 0)

theorem rational (v : Fin 2 → ℤ) : Defined ((B.lifted h).W v) := by
  have hg := Frame.descent (B.marked h) B.ha B.hx (B.eva h) (B.evr h) (B.evs h)
    (line_at_one ..) (line_at_one ..)
  have he := hg.all (v 1) (v 0)
  rw [expand v]
  exact he

def destination : (B.lifted h).Destination where
  a := B.a
  r := B.r
  s := B.s
  ha := B.ha
  hs := B.hs
  eva := B.eva h
  evr := B.evr h
  evs := B.evs h
  values := B.rational h

def frame := (B.destination h).frame

theorem mark : (B.frame h).Mark second B.x B.y :=
  (B.destination h).mark (B.marked h) (line_at_one ..) (line_at_one ..)

theorem first_axis : (B.frame h).e = first := rfl

def curve (B : Input K) : WeierstrassCurve.Affine K := ⟨B.r,B.s,B.a,0,0⟩

theorem frame_curve : (B.frame h).curve = B.curve := rfl

end Chart.Input
end ECSolve
