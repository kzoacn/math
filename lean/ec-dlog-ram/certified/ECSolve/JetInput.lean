import ECSolve.JetCells
import ECSolve.Panel

/-!
# Finite input of a marked path

The constant seeds and the selected anchor are separate arguments.
Only the first `K+1` entries of each input list will be read.
-/

namespace ECSolve.Jet

open ECSolve.TraceRead PowerSeries ECIdentity.Uniqueness

structure Input (ι L : Type*) where
  a : List L
  r : List L
  s : List L
  ξ : ι → List L

namespace Input

variable {ι L : Type*} [Field L] {z : ι → L} {o : ι} {K : ℕ}
  {A : Input ι L} {P : Chart.Path z o}

structure Rep (A : Input ι L) (P : Chart.Path z o) (K : ℕ) : Prop where
  ha : cut L K (Dense.decode A.a : L⟦X⟧) = cut L K P.a
  hr : cut L K (Dense.decode A.r : L⟦X⟧) = cut L K P.r
  hs : cut L K (Dense.decode A.s : L⟦X⟧) = cut L K P.s
  hξ : ∀ i, cut L K (Dense.decode (A.ξ i) : L⟦X⟧) = cut L K (P.ξ i)

theorem Rep.a (h : A.Rep P K) : (Cell.load K A.a).Rep P.a :=
  (Cell.rep_load _ _).congr h.ha

theorem Rep.r (h : A.Rep P K) : (Cell.load K A.r).Rep P.r :=
  (Cell.rep_load _ _).congr h.hr

theorem Rep.s (h : A.Rep P K) : (Cell.load K A.s).Rep P.s :=
  (Cell.rep_load _ _).congr h.hs

theorem Rep.ξ (h : A.Rep P K) (i : ι) : (Cell.load K (A.ξ i)).Rep (P.ξ i) :=
  (Cell.rep_load _ _).congr (h.hξ i)

end Input
end ECSolve.Jet
