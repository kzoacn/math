import ECSolve.PaperSphereComplete

namespace ECSolve.FineDigits.Sphere
open ECIdentity.Digits

def subsets (a : ℕ) : Finset (Col a) ≃ (Col a → Bool) where
  toFun s i := decide (i ∈ s)
  invFun f := Finset.univ.filter (fun i => f i)
  left_inv s := by ext; simp
  right_inv f := by funext; simp

def subsetIndex (a : ℕ) : Finset (Col a) ≃ Fin (2^(2*a-1+a)) :=
  (subsets a).trans ((Equiv.arrowCongr finSumFinEquiv finTwoEquiv.symm).trans finFunctionFinEquiv)

def address : Addresses := fun a k =>
  let t := (Equiv.prodCongr (Equiv.refl (Fin (k+1))) (subsetIndex a)).trans finProdFinEquiv
  let e := (Equiv.optionCongr ((Equiv.prodCongr finTwoEquiv.symm t).trans finProdFinEquiv)).trans
    (finSuccEquiv _).symm
  e.trans (finCongr ((Fintype.card_congr e).trans (Fintype.card_fin _)).symm)

end ECSolve.FineDigits.Sphere
