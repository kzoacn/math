import ECSolve.ProjectRead
import ECSolve.ProjectArithmetic
import ECSolve.QuotientLinearOrder

/-!
# Uniform binary programs for the rational recovery system

A monomial is represented by its exponent and the ordered support of its
squarefree part. The matrix entry program consumes this support directly.
The output pass enumerates the terms and reads the numerator coordinates
of the solution. All coefficient lists use increasing powers.
-/

namespace ECSolve.Project

def jetStep {K : Type*} [Field K] (k : ℕ) (p q : List K) :=
  (Jet.mul k p q).val

theorem jetFold_length {K : Type*} [Field K] (k : ℕ) (ps : List (List K)) :
    (ps.foldr (jetStep k) [1]).length ≤ k+1 := by
  cases ps with
  | nil => exact Nat.succ_le_succ (Nat.zero_le k)
  | cons p ps => exact Jet.mul_length _ _ _

theorem seriesProd_fold {ι K : Type*} [Field K] (k : ℕ)
    (v : ι → TraceRead.Run (List K)) (s : List ι) :
    (seriesProd k v s).val = (s.map fun i => (v i).val).foldr (jetStep k) [1] := by
  induction s with
  | nil => rfl
  | cons i s ih => exact congrArg (jetStep k (v i).val) ih

end ECSolve.Project

namespace ECSolve.TraceCRT.BinaryPT.PField
open QuotientLinear
open Degree.System (Row Col Term term terms)

variable {I : Type} {X : I → Tree} {K : I → Type}
  [∀ i, Pack (K i)] [∀ i, Field (K i)] {k : I → ℕ}

theorem jetProduct (hK : PField X K) (hk : P X k) (hks : Small X k)
    {ps : ∀ i, List (List (K i))} (hp : P X ps) :
    P X (fun i => (ps i).foldr (Project.jetStep (k i)) [1]) := by
  obtain ⟨d,hd⟩ := hK.bounded.list hks.succ
  refine hp.foldr hK.one.singleton ?_ ⟨d,fun i j _ => hd i ⟨_,Project.jetFold_length _ _⟩⟩
  intro J Y σ h p q hx hy
  exact (hK.pull h).jetMul (hk.pull h) hx hy

variable {A : I → Type} [∀ i, LayoutOrder (A i)] [∀ i, Pack (A i)]
  [∀ i, DecidableEq (A i)] {y₀ : ∀ i, A i → K i}
  {a : ∀ i, Term (A i) (k i)}

theorem systemTerm (hK : PField X K) (hk : P X k) (hy : PF X y₀) (ha : P X a) :
    P X (fun i => term 1 (y₀ i) (a i)) := by
  have hp := ha.snd.selected.map (f := y₀) (fun {_ _ _} h {_} _ hi => hy h hi)
  refine ((ha.termFits hk).ite (hK.prod hp) hK.zero).congr ?_
  intro i
  rw [(valid _).select_prod,term,one_pow,one_mul]

theorem systemExtract (hK : PField X K) (hk : P X k) (hks : Small X k)
    {v : ∀ i, A i → List (K i)} {g : ∀ i, TraceRead.Run (List (K i))}
    {n : ∀ i, Fin (2*k i+1)}
    (hv : PF X v) (hg : P X (fun i => (g i).val)) (hn : P X n) (ha : P X a) :
    P X (fun i => (Project.extract (labels (A i)) (fun j => ⟨v i j,1⟩)
      (g i) (n i) (a i)).val) := by
  have ht := (P.const X 2).nmul hk
  have hts := (Small.const X 2).mul hks
  have hp : P X (fun i => (Project.seriesProd (2*k i) (fun j => ⟨v i j,1⟩)
      (Project.select (labels (A i)) (a i).2)).val) := by
    refine (hK.jetProduct ht hts (ha.snd.selected.map (f := v) (fun {_ _ _} h {_} _ hi => hv h hi))).congr ?_
    intro i
    rw [Project.seriesProd_fold]
  have hc := hK.denseRead (hK.jetMul ht hp hg) (hn.finVal.nsub ha.fst.finVal)
  have hb := (ha.termFits hk).band (ha.fst.finVal.nle hn.finVal)
  refine (hb.bite hc hK.zero).congr ?_
  intro i
  simp only [Project.extract,Bool.and_eq_true,decide_eq_true_eq]
  split <;> rfl

variable [∀ i, FaithfulPack (A i)]
    {U : ∀ i, A i → Bool → List (K i)} {u : ∀ i, (A i → Bool) → List (K i)}

theorem systemEntry (hK : PField X K) (hk : P X k) (hks : Small X k)
    (hy : PF X y₀) (hU : PF₂ X U) (hu : PF X u) :
    PF₂ X (fun i (r : Row (A i) (k i)) (c : Col (A i) (k i)) =>
      (Project.entry (labels (A i)) (y₀ i) (U i) (u i) r c).val) := by
  intro J Y σ hs r c hr hc
  apply hr.sumCases
  · intro L Z τ ht a he _
    have h := hs.trans ht
    have hd := (hK.pull h).systemTerm (y₀ := fun j => y₀ (σ (τ j)))
      (hk.pull h) (hy.pull h) (hc.snd.pull ht)
    refine ((hc.fst.pull ht).bite hd (hK.zero.pull h)).congr ?_
    intro j
    dsimp only
    rw [he j,Project.entry,Project.entryWith]
    split
    · exact (Project.destination_eq (valid (A (σ (τ j))))
        (fun i => ⟨y₀ (σ (τ j)) i,1⟩) (c (τ j)).2).symm
    · rfl
  · intro L Z τ ht z he hz
    have h := hs.trans ht
    let v := fun j (b : A (σ (τ j))) => U (σ (τ j)) b ((z j).1 b)
    let g : ∀ j, TraceRead.Run (List (K (σ (τ j)))) := fun j =>
      if (c (τ j)).1 then ⟨u (σ (τ j)) (z j).1,1⟩ else ⟨[-1],3⟩
    have hv : PF Z v := by
      intro M T ρ hr b hb
      exact hU (h.trans hr) hb ((hz.fst.pull hr).branchApply hb)
    have hg : P Z (fun j => (g j).val) := by
      refine ((hc.fst.pull ht).bite (hu h hz.fst) ((hK.neg hK.one).singleton.pull h)).congr ?_
      intro j
      dsimp only [g]
      split <;> rfl
    refine ((hK.pull h).systemExtract (v := v) (hk.pull h) (hks.pull h) hv (g := g) hg
      hz.snd (hc.snd.pull ht)).congr ?_
    intro j
    dsimp only
    rw [he j]
    rfl

theorem systemRead (hK : PField X K) (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length))
    (hk : P X k) (hks : Small X k) (hy : PF X y₀)
    {x : ∀ i, Col (A i) (k i) → K i} (hx : PF X x) :
    P X (fun i => (Project.read (labels (A i)) (y₀ i) (x i)).val) := by
  have ht : P X (fun i => (terms (labels (A i)) (k i)).map fun a =>
      term 1 (y₀ i) a * x i (false,a)) := by
    apply (hs.termList hsize hk hks).map
    intro J Y σ h a _ ha
    exact hK.mulFn h ((hK.pull h).systemTerm (y₀ := fun j => y₀ (σ j))
      (hk.pull h) (hy.pull h) ha)
      (hx h ((P.const Y false).pair ha))
  refine (hK.sum ht).congr ?_
  intro i
  exact (Project.accumulate_eq (valid _) (fun j => ⟨y₀ i j,1⟩)
    (fun j => ⟨x i j,1⟩) (terms (labels (A i)) (k i))).symm

end ECSolve.TraceCRT.BinaryPT.PField
