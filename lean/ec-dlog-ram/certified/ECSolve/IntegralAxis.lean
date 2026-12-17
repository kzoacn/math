import ECSolve.IntegralProgram

/-!
# Dynamic axes for the Gaussian application

The extra distinguished direction comes first. Each direction is paired
with one boolean to provide the two unit-cube coordinates used in a tile.
-/

namespace ECSolve.Integral

open BinaryEC.Poisson BinaryEC.ThetaBox ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {α : I → Type} [∀ i, Pack (α i)]
    {f : ∀ i, (α i → ℚ) → Pair}

theorem RationalOracle.pull (hf : RationalOracle X f)
    {J : Type} {Y : J → Tree} {σ : J → I} (h : BinaryPT.Sub X Y σ) :
    RationalOracle Y (fun t => f (σ t)) :=
  fun {_ _ _} h' {_} hx => hf (h.trans h') hx

namespace Program

def axisIndex (d : ℕ) : Axis (Fin d) × Bool ≃ Fin ((d+1)*2) :=
  ((headEquiv d).symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv

variable {d n : I → ℕ}

theorem head_index {v : ∀ i, Axis (Fin (d i))} (hv : P X v) :
    P X (fun i => (headEquiv (d i)).symm (v i)) := by
  apply hv.sumCases
  · intro J Y σ _ a ha _
    exact (P.const Y 0).of_encode fun t => by rw [ha t]; rfl
  · intro J Y σ _ a ha h
    exact h.finVal.succ.of_encode fun t => by rw [ha t]; rfl

theorem head_value {v : ∀ i, Fin (d i+1)} (hv : P X v) :
    P X (fun i => headEquiv (d i) (v i)) := by
  apply (hv.finVal.eq (P.const X 0)).boolCases
  · intro J Y σ _ he
    have hz : P Y (fun t => (Sum.inl () : Axis (Fin (d (σ t))))) := (P.unit Y).inl
    exact hz.congr fun t => by
      rw [show v (σ t) = 0 from Fin.ext (of_decide_eq_true (he t)), head_zero]
  · intro J Y σ hs he
    have hl (t) : (v (σ t)).val.pred < d (σ t) := by
      have h := of_decide_eq_false (he t)
      have := (v (σ t)).isLt
      rw [Nat.pred_eq_sub_one]
      omega
    have hz : P Y (fun t => (Sum.inr (⟨(v (σ t)).val.pred, hl t⟩ : Fin (d (σ t))) :
        Axis (Fin (d (σ t))))) := ((hv.finVal.pull hs).pred.finMk hl).inr
    apply hz.congr
    intro t
    rw [← head_succ]
    congr 1
    apply Fin.ext
    rw [Fin.val_succ]
    exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (of_decide_eq_false (he t)))

theorem axis_index (X : I → Tree) (d : I → ℕ) :
    PF X (fun i v => axisIndex (d i) v) := by
  intro J Y σ _ v hv
  have hp := hv.snd.boolToNat.nadd ((P.const Y 2).nmul (head_index hv.fst).finVal)
  apply hp.of_encode
  intro t
  have he (b : Bool) : b.toNat = (finTwoEquiv.symm b).val := by cases b <;> rfl
  rw [he]
  rfl

theorem axis_value (X : I → Tree) (d : I → ℕ) :
    PF X (fun i v => (axisIndex (d i)).symm v) := by
  intro J Y σ _ v hv
  have h₁ : P Y (fun t => (v t).divNat) := hv.finVal.ndiv (P.const Y 2)
  have h₂ : P Y (fun t => (v t).modNat) := hv.finVal.nmod (P.const Y 2)
  have hb : P Y (fun t => finTwoEquiv (v t).modNat) := by
    apply (h₂.eq (P.const Y (1 : Fin 2))).congr
    intro t
    by_cases h : (v t).modNat = 1 <;> simp [finTwoEquiv, h]
  exact (head_value h₁).pair hb

theorem axis_sum (hd : P X d) (hs : Small X d)
    {g : ∀ i, Axis (Fin (d i)) → ℚ} (hg : PF X g) :
    P X (fun i => ∑ a, g i a) := by
  have hl : PF X (fun i j => g i (headEquiv (d i) j)) :=
    fun {_ _ _} he {_} hj => hg he (head_value hj)
  exact (hd.succ.qsumFin hs.succ hl).congr fun i =>
    Fintype.sum_equiv (headEquiv (d i)) _ _ fun _ => rfl

theorem axis_prod (hd : P X d) (hs : Small X d)
    {g : ∀ i, Axis (Fin (d i)) → ℚ} (hg : PF X g) :
    P X (fun i => ∏ a, g i a) := by
  have hl : PF X (fun i j => g i (headEquiv (d i) j)) :=
    fun {_ _ _} he {_} hj => hg he (head_value hj)
  exact (hd.succ.qprodFin hs.succ hl).congr fun i =>
    Fintype.prod_equiv (headEquiv (d i)) _ _ fun _ => rfl

/-- Number of grid points in one integration on the doubled axes. -/
def axisVisits (d p : ℕ) := (2^23*p+1)^((d+1)*2)

theorem axis_visits (hd : P X d) (hs : Small X d) (hn : P X n) :
    P X (fun i => axisVisits (d i) (n i)) :=
  (((P.const X (2^23)).nmul hn).succ).npow
    (hd.succ.nmul (P.const X 2)) (hs.succ.mul (Small.const X 2))

theorem eval_axis_program (hd : P X d) (hs : Small X d) (hn : P X n) (hb : Small X n)
    (hv : Small X (fun i => axisVisits (d i) (n i)))
    {g : ∀ i, (Axis (Fin (d i)) × Bool → ℚ) → Pair}
    (hg : RationalOracle X g) : P X (fun i => eval (n i) (g i)) :=
  eval_program (e := fun i => axisIndex (d i)) (axis_index X d)
    (hd.succ.nmul (P.const X 2)) (hs.succ.mul (Small.const X 2)) hn hb hv hg

end Program
end ECSolve.Integral
