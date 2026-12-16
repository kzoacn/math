import ECSolve.ExpandRun
import ECSolve.ExpandEdge

/-!
# Explicit orders for all finite index sets

Enumeration of the ordinary slots skips the two endpoints of the edge.
The three copies of a quotient index are concatenated independently.
Column pairs and the sign and normalization slots have direct integer
indices.  The enumerations here use no search through the field.
-/

namespace ECSolve.Expand

open Finset ECIdentity ECIdentity.Digits

variable {α β : Type*} {m n B d : ℕ}

namespace Dense.Order

def fin (n : ℕ) : Order (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

def map (e : α ≃ β) (a : Order α) : Order β where
  list := a.list.map e
  distinct := a.distinct.map e.injective
  full y := List.mem_map.mpr ⟨e.symm y, a.full _, e.apply_symm_apply y⟩

def sigma {γ : α → Type*} (a : Order α) (b : ∀ i, Order (γ i)) : Order (Σ i, γ i) where
  list := a.list.flatMap fun i => (b i).list.map (Sigma.mk i)
  distinct := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (b i).distinct.map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    · apply (List.nodup_iff_pairwise_ne.mp a.distinct).imp
      intro i j hij
      apply List.disjoint_iff_ne.mpr
      intro x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun e => hij (Sigma.mk.inj e).1
  full x := List.mem_flatMap.mpr
    ⟨x.1, a.full _, List.mem_map.mpr ⟨x.2, (b x.1).full _, rfl⟩⟩

def prod (a : Order α) (b : Order β) : Order (α × β) :=
  map (Equiv.sigmaEquivProd α β) (a.sigma (fun _ => b))

end Dense.Order

def sumOrder (x : Fin m ≃ α) (y : Fin n ≃ β) : Fin (m+n) ≃ α ⊕ β :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr x y)

def prodOrder (x : Fin m ≃ α) (y : Fin n ≃ β) : Fin (m*n) ≃ α × β :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr x y)

def colOrder (d : ℕ) : Fin (3*d-1) ≃ Col d :=
  (finCongr (by omega : 3*d-1 = (2*d-1)+d)).trans finSumFinEquiv.symm

def labelOrder (d : ℕ) : Fin (Edge.labelCount d) ≃ Edge.Label d :=
  (finCongr (by rw [Edge.labelCount_eq, sq] :
    Edge.labelCount d = (3*d-1)+(3*d-1)*(3*d-1))).trans
      (sumOrder (colOrder d) (prodOrder (colOrder d) (colOrder d)))

def tagOrder (d : ℕ) : Fin (edgeTags d) ≃ Edge.Tag d :=
  let c := colOrder d
  let a := Equiv.refl (Fin (Edge.labelCount d))
  let e := sumOrder (Equiv.refl (Fin 3)) (sumOrder c (sumOrder c (sumOrder (prodOrder c c) a)))
  (finCongr (by rw [edgeTags, Edge.labelCount_eq]; ring)).trans e

def slotOrder (d : ℕ) : Fin (edgeSlots d) ≃ EdgeSlot d :=
  (finCongr (by rw [edgeSlots, two_mul])).trans
    (sumOrder finOneEquiv (sumOrder (tagOrder d) (tagOrder d)))

def slots (d : ℕ) : Dense.Order (EdgeSlot d) :=
  Dense.Order.map (slotOrder d) (Dense.Order.fin _)

def restOrder {n j : ℕ} (hj : j < n) : Fin (n-1) ≃ ↥(Telescope.rest n j) where
  toFun i := ⟨if i.val < j then i.val else i.val + 2, by
    simp only [Telescope.rest, mem_erase, mem_range]
    split <;> omega⟩
  invFun x := ⟨if x.val < j then x.val else x.val - 2, by
    have hx := x.property
    simp only [Telescope.rest, mem_erase, mem_range] at hx
    split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    simp only
    split_ifs <;> omega
  right_inv x := by
    have hx := x.property
    simp only [Telescope.rest, mem_erase, mem_range] at hx
    apply Subtype.ext
    simp only
    split_ifs <;> omega

theorem rest_card {n j : ℕ} (hj : j < n) : (Telescope.rest n j).card = n-1 := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr (restOrder hj)).symm

def ordinaryOrder (w : Word B d) (j : Edge.Step w) :
    Fin (Edge.ordinaryCount w j.val) ≃ Edge.OrdinarySlot w j.val :=
  (finCongr (by rw [Edge.ordinaryCount_eq, rest_card j.isLt, mul_comm])).trans
    (sumOrder finOneEquiv (prodOrder (restOrder j.isLt) finTwoEquiv))

def rangeOrder (n : ℕ) : Fin n ≃ ↥(range n) where
  toFun i := ⟨i.val, mem_range.mpr i.isLt⟩
  invFun x := ⟨x.val, mem_range.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def quotientOrder (w : Word B d) (j : Edge.Step w) :
    Fin (Edge.quotientCount w j.val) ≃ Edge.QuotientSlot w j.val :=
  (finCongr (Edge.quotientCount_eq w j.val)).trans
    (sumOrder finOneEquiv (rangeOrder _))

def modeOrder (k : ℕ) : Dense.Order (Joint.Mode k) :=
  Dense.Order.map finFunctionFinEquiv.symm (Dense.Order.fin _)

def queryOrder (w : Word B d) : Dense.Order (Request w) :=
  (Dense.Order.fin d).prod ((Dense.Order.fin (schedule w).length).sigma
    (fun j => modeOrder (Edge.quotientCount w j.val)))

end ECSolve.Expand
