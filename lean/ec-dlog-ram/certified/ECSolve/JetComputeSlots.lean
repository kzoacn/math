import ECSolve.JetComputePath
import ECSolve.JetSlots
import ECSolve.ExpandPExternal

/-!
# Uniform binary computation of the edge rows

The individual row program needs binary access to the column count.
Producing the entire table additionally requires a numerical bound on
that count. Both programs are uniform across fields and precisions.
-/

namespace ECSolve.Jet.PI

open TraceCRT.BinaryPT ECIdentity ECIdentity.Digits

attribute [local instance] Pullback.colOrder

variable {I : Type} {X : I → Tree} {L : I → Type} [∀ i, Pack (L i)] [∀ i, Field (L i)]
    {d k : I → ℕ} {A : ∀ i, Input (Col (d i)) (L i)}
    {o : ∀ i, Col (d i)} {z : ∀ i, Col (d i) → L i}
    {c : ∀ i, Edge.Label (d i) → L i}

private theorem ordered_val {F : Type} [Field F] {d : ℕ} (a : Input (Col d) F)
    (z : Col d → F) (o : Col d) (c : Edge.Label d → F) (k : ℕ) (j : Expand.EdgeSlot d) :
    (a.ordered z o c k j).val = (a.guarded z o (c ∘ Expand.labelOrder d) k j).val := rfl

private theorem by_label (ha : PI X A) (hL : PField X L) (hd : P X d)
    (hk : P X k) (sk : Small X k) (ho : P X o) (hz : PF X z) (hc : PF X c) :
    PF X (fun i j => ((A i).guarded (z i) (o i) (c i ∘ Expand.labelOrder (d i)) (k i) j).val) := by
  have hl : PF₂ X (fun i (u v : Col (d i)) =>
      @decide (Edge.precedes u v) ((Pullback.colOrder _).toDecidableLT _ _)) :=
    fun {_ _ _} hs {_ _} hu hv => Expand.Bits.col_lt (hd.pull hs) hu hv
  have he : PF X (fun i => c i ∘ Expand.labelOrder (d i)) :=
    fun {_ _ _} hs {_} hj => hc hs ((Expand.Bits.labels hd).read hs hj)
  intro J Y σ hs j hj
  exact ha.guarded (a := fun i => Edge.labelCount (d i))
    (c := fun i => c i ∘ Expand.labelOrder (d i)) hL hk sk ho hz hl he hs hj

theorem ordered (ha : PI X A) (hL : PField X L) (hd : P X d)
    (hk : P X k) (sk : Small X k) (ho : P X o) (hz : PF X z) (hc : PF X c) :
    PF X (fun i j => ((A i).ordered (z i) (o i) (c i) (k i) j).val) := by
  intro J Y σ hs j hj
  exact (ha.by_label hL hd hk sk ho hz hc hs hj).congr
    fun t => (ordered_val (A (σ t)) (z (σ t)) (o (σ t)) (c (σ t)) (k (σ t)) (j t)).symm

theorem table (ha : PI X A) (hL : PField X L) (hd : P X d) (sd : Small X d)
    (hk : P X k) (sk : Small X k) (ho : P X o) (hz : PF X z) (hc : PF X c) :
    P X (fun i => ((A i).table (z i) (o i) (c i) (k i)).val) := by
  simp only [Input.table,Expand.Dense.tabulate_val]
  refine (Expand.Bits.slots_program hd sd).map
    (f := fun i j => ((A i).ordered (z i) (o i) (c i) (k i) j).val) ?_
  intro J Y σ hs j _ hj
  exact ha.ordered hL hd hk sk ho hz hc hs hj

end ECSolve.Jet.PI
