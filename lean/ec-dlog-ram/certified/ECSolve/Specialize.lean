import ECSolve.Section
import ECSolve.AtOne

/-!
# Specialization of a marked net

Every invocation of specialization is accompanied by a witness for a
denominator which does not vanish at one. The Ward identity is polynomial.
-/

noncomputable section
namespace ECSolve
open PowerSeries

variable {A K : Type*} [AddCommGroup A] [Field K]

namespace Frame

variable (F : Frame A K⟦X⟧)

structure Destination (F : Frame A K⟦X⟧) where
  a : K
  r : K
  s : K
  ha : a ≠ 0
  hs : s ≠ 0
  eva : AtOne F.a a
  evr : AtOne F.r r
  evs : AtOne F.s s
  values : ∀ v, Defined (F.W v)

namespace Destination
variable {F} (D : F.Destination)

def net (v : A) := Classical.choose (D.values v)

theorem eval (v : A) : AtOne (F.W v) (D.net v) := Classical.choose_spec (D.values v)

theorem law : ECIdentity.Uniqueness.FullIdentity D.net := by
  intro p q r s
  apply AtOne.zero_iff _ (F.law p q r s)
  exact ((((D.eval _).mul (D.eval _)).mul (D.eval _)).mul (D.eval _)).add
    ((((D.eval _).mul (D.eval _)).mul (D.eval _)).mul (D.eval _)) |>.add
    ((((D.eval _).mul (D.eval _)).mul (D.eval _)).mul (D.eval _))

def frame : Frame A K where
  W := D.net
  e := F.e
  a := D.a
  r := D.r
  s := D.s
  ha := D.ha
  hs := D.hs
  law := D.law
  origin := (D.eval 0).zero_iff F.origin
  odd v := (D.eval _).unique (by rw [F.odd]; exact (D.eval _).neg)
  one := (D.eval _).unique (by rw [F.one]; exact AtOne.one)
  two := (D.eval _).unique (by rw [F.two]; exact D.eva)
  three := (D.eval _).unique (by rw [F.three]; exact D.evs.mul (D.eva.pow 2))
  four := (D.eval _).unique
    (by rw [F.four]; exact (D.eva.pow 4).mul ((D.evr.mul D.evs).sub D.eva))

theorem X (v : A) : AtOne (F.X v) (D.frame.X v) :=
  ((D.eval _).mul (D.eval _)).neg

theorem Y (v : A) : AtOne (F.Y v) (D.frame.Y v) :=
  (D.eval _).mul ((D.eval _).pow 2)

theorem mark {v : A} {x y : K⟦X⟧} {x' y' : K} (h : F.Mark v x y)
    (hx : AtOne x x') (hy : AtOne y y') : D.frame.Mark v x' y' := by
  refine ⟨(D.eval v).unique (by rw [h.1]; exact AtOne.one),
    (D.eval (v+F.e)).unique (by rw [h.2.1]; exact AtOne.one),
    (D.X v).unique (h.2.2.1.symm ▸ hx), (D.Y v).unique ?_⟩
  rw [h.2.2.2]
  exact D.eva.mul hy

end Destination
end Frame

end ECSolve
