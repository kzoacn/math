import ECSolve.PaperUniformizerCoeffConcrete
import ECSolve.ExpandExplicit

namespace ECSolve.FineDigits.Newton.Formula
open ECIdentity Joint Digits
attribute [local instance] Pullback.colOrder
variable {B a n Y d : ℕ} {ha : 0 < a} {h : Col a → ℕ} {w : Word Y d}
  {v : Pullback.Forms B a}

def explicitOrd (hb : 2 < B) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms B a)
    (X : Fin a → Formula n) (i : Fin (Edge.ordinaryCount w j.val)) (u : Col a) :=
  affine hb (fun z => v (Expand.ordinaryArg w j i).1 (Expand.ordinaryArg w j i).2 z u) X

def explicitQuo (hb : 2 < B) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms B a)
    (X : Fin a → Formula n) (i : Fin (Edge.quotientCount w j.val)) (u : Col a) :=
  affine hb (fun z => v (Y^(Expand.quotientArg w j i).2) 0 z u) X

def explicitExt (hb : 2 < B) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms B a)
    (X : Fin a → Formula n) (i : Fin (Edge.labelCount a)) :=
  quad hb (fun z => FineDigits.external w v z j.val (Expand.labelOrder a i)) X

def explicit (hb : 2 < B) (w : Word Y d) (j : Edge.Step w)
    (v : Pullback.Forms B a) (X : Fin a → Formula n)
    (l : Fin (Edge.ordinaryCount w j.val) → Formula n)
    (p : Fin (Edge.quotientCount w j.val) → Piece n) :=
  all (Expand.colOrder a) (Expand.mult w j) (explicitOrd hb w j v X) (explicitQuo hb w j v X)
    (explicitExt hb w j v X) l p

theorem reindex (hb : 2 < B) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms B a)
    (X : Fin a → Formula n) :
    (∀ i, explicitOrd hb w j v X i = ordinaryDigits hb w j.val v X (Expand.ordPerm w j i)) ∧
    (∀ i, explicitQuo hb w j v X i = quotientDigits hb w j.val v X (Expand.quoPerm w j i)) ∧
    (∀ i, explicitExt hb w j v X i = externalDigits hb w j.val v X (Expand.extPerm a i)) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · funext u
    simp only [explicitOrd,Expand.ordinaryArg,ordinaryDigits,ordinaryForm,Edge.ordinaryArg,
      Expand.ordPerm,Equiv.trans_apply,Equiv.apply_symm_apply]
  · funext u
    simp only [explicitQuo,Expand.quotientArg,quotientDigits,quotientForm,Edge.quotientArg,
      Expand.quoPerm,Equiv.trans_apply,Equiv.apply_symm_apply]
  · rw [explicitExt,externalDigits]
    congr 1
    funext z
    simp [externalForm,Expand.label_reindex]

theorem explicit_poly (hb : 2 < B) (w : Word Y d) (j : Edge.Step w)
    (v : Pullback.Forms B a) (X : Fin a → Formula n)
    (l : Fin (Edge.ordinaryCount w j.val) → Formula n)
    (p : Fin (Edge.quotientCount w j.val) → Piece n)
    (hX : ∀ i, Degree 1 (X i)) (hl : ∀ i, Degree 1 (l i)) (hp : ∀ i, (p i).Linear)
    (t : Option (Edge.Tag a)) : Degree 2 (explicit hb w j v X l p t) :=
  all_poly _ _ _ _ _ _ _ (fun _ _ => affine_poly hb _ X hX)
    (fun _ _ => affine_poly hb _ X hX) (fun _ => quad_poly hb _ X hX) hl hp t

theorem explicit_weight (hb : 2 < B) (j : Edge.Step w)
    (X : Fin a → Formula n) (l : Fin (Edge.ordinaryCount w j.val) → Formula n)
    (p : Fin (Edge.quotientCount w j.val) → Piece n)
    (hv : RepresentsAll ha h w v) (hy : Odd Y)
    {u : ℕ} (hu : scalarBits Y d B a ≤ u)
    (hX : ∀ i, (X i).weight ≤ u) (hl : ∀ i, (l i).weight ≤ u) (hp : ∀ i, (p i).Small u)
    (t : Option (Edge.Tag a)) :
    (explicit hb w j v X l p t).weight ≤
      allWeight (3*a-1) (Edge.ordinaryCount w j.val) (Edge.quotientCount w j.val)
        (quadWeight a u) := by
  obtain ⟨ho,hr,hq⟩ := digits_weight hb hv j.isLt X hX hu
  obtain ⟨h₁,h₂,h₃⟩ := reindex hb w j v X
  have hf : affineWeight a u ≤ quadWeight a u := by unfold quadWeight; omega
  have hh : u ≤ quadWeight a u := by unfold affineWeight at hf; omega
  unfold explicit
  refine all_weight _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (fun i => (hl i).trans hh) ?_ t
  · intro i
    have hu' : Y.log2 ≤ u := by unfold scalarBits at hu; omega
    obtain ⟨hm,hi,_⟩ := Expand.mult_bounds hy j i
    have hpow := ((Nat.log2_self_le (Nat.ne_of_gt hm)).trans hi).trans_lt Nat.lt_log2_self
    exact (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)).trans
      (hu'.trans hh)
  · intro i r; rw [h₁]; exact (ho _ r).trans hf
  · intro i r; rw [h₂]; exact (hr _ r).trans hf
  · intro i; rw [h₃]; exact hq _
  · intro i
    exact ⟨(hp i).1.trans hh,(hp i).2.1.trans hh,(hp i).2.2.trans hh⟩

open PaperRate PaperRate.LiftedSearch Normalize Primary TraceCRT.BinaryPT

theorem explicit_batch_budget (c h₀ : ℕ) : ∃ s, ∀ (D : CurveInput) (n : ℕ),
    let q := bitSpan D.q
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    ∀ {F : Type} [Field F] (unit : List F) (rows : List (List F)) (nodes : List F)
      (w : Word (input D).B (input D).d) (j : Edge.Step w)
      (v : Pullback.Forms (radix D) (width D)) (ha : 0 < width D) (h : Col (width D) → ℕ)
      (X : Fin (width D) → Formula n)
      (l : Fin (Edge.ordinaryCount w j.val) → Formula n)
      (p : Fin (Edge.quotientCount w j.val) → Piece n),
      RepresentsAll ha h w v →
      n ≤ overhead c q → nodes.length ≤ overhead h₀ q*(input D).B^2 →
      (∀ i, (X i).weight ≤ overhead c q) → (∀ i, (l i).weight ≤ overhead c q) →
      (∀ i, (p i).Small (overhead c q)) →
      (formulaBatch M unit rows (explicit (radix_gt_two D) w j v X l p) nodes).cost ≤
        overhead s q*(input D).B^6 := by
  have hc : Low (fun _ q => overhead c q) := ⟨c,fun _ _ _ => le_rfl⟩
  have hu := bitBound_low.add hc
  have hw := quadWeight_low Low.width_low hu
  obtain ⟨a,ha⟩ := (((Low.const 3).mul Low.width_low).add ((Low.const 4).mul Low.dim_low)).add hw
  obtain ⟨b,hb⟩ := allWeight_budget a
  obtain ⟨s,hs⟩ := formulaBatch_budget b c h₀
  refine ⟨s,fun D n {F} _ unit rows nodes w j v hpos h X l p hv hn hz hX hl hp =>
    hs D n unit rows _ nodes (fun t => ?_) hn hz⟩
  let q := bitSpan D.q
  let u := bitBound (radix D) (width D) (input D).d + overhead c q
  have huu : scalarBits (input D).B (input D).d (radix D) (width D) ≤ u := by
    have := endpoint_log D
    unfold scalarBits u bitBound
    omega
  have hc' : overhead c q ≤ u := Nat.le_add_left _ _
  have hp' (i) : (p i).Small u :=
    ⟨(hp i).1.trans hc',(hp i).2.1.trans hc',(hp i).2.2.trans hc'⟩
  apply (explicit_weight (radix_gt_two D) j X l p hv (input D).hb huu
    (fun i => (hX i).trans hc') (fun i => (hl i).trans hc') hp' t).trans
  have hi : 3*width D+4*(input D).d+quadWeight (width D) u ≤ overhead a q :=
    ha (selector D.presentation.p) q (bitSpan_gt_one _)
  have ho := (Edge.counts j.isLt).1
  have hr := (Edge.counts j.isLt).2.1
  apply hb q _ _ _ _ (bitSpan_gt_one _) <;> omega

end ECSolve.FineDigits.Newton.Formula
