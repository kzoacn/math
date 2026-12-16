import ECSolve.PaperUniformizerCoeffPoly

namespace ECSolve.FineDigits.Newton.Formula
open ECIdentity Joint Digits
attribute [local instance] Pullback.colOrder
variable {B a n Y d j m : ℕ} {ha : 0 < a} {h : Col a → ℕ} {w : Word Y d}
  {v : Pullback.Forms B a}

noncomputable def edge (hb : 2 < B) (e : Fin m ≃ Col a) (w : Word Y d) (j : ℕ)
    (v : Pullback.Forms B a) (X : Fin a → Formula n)
    (l : Fin (Edge.ordinaryCount w j) → Formula n)
    (p : Fin (Edge.quotientCount w j) → Piece n) :=
  all e (Edge.multiplier w j) (ordinaryDigits hb w j v X) (quotientDigits hb w j v X)
    (externalDigits hb w j v X) l p

theorem edge_poly (hb : 2 < B) (e : Fin m ≃ Col a) (w : Word Y d) (j : ℕ)
    (v : Pullback.Forms B a) (X : Fin a → Formula n)
    (l : Fin (Edge.ordinaryCount w j) → Formula n)
    (p : Fin (Edge.quotientCount w j) → Piece n)
    (hX : ∀ i, Degree 1 (X i)) (hl : ∀ i, Degree 1 (l i)) (hp : ∀ i, (p i).Linear)
    (t : Option (Edge.Tag a)) : Degree 2 (edge hb e w j v X l p t) :=
  all_poly _ _ _ _ _ _ _ (fun _ _ => affine_poly hb _ X hX)
    (fun _ _ => affine_poly hb _ X hX) (fun _ => quad_poly hb _ X hX) hl hp t

theorem edge_weight (hb : 2 < B) (e : Fin m ≃ Col a)
    (X : Fin a → Formula n) (l : Fin (Edge.ordinaryCount w j) → Formula n)
    (p : Fin (Edge.quotientCount w j) → Piece n)
    (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length) (hy : Odd Y)
    {u : ℕ} (hu : scalarBits Y d B a ≤ u)
    (hX : ∀ i, (X i).weight ≤ u) (hl : ∀ i, (l i).weight ≤ u) (hp : ∀ i, (p i).Small u)
    (t : Option (Edge.Tag a)) :
    (edge hb e w j v X l p t).weight ≤
      allWeight m (Edge.ordinaryCount w j) (Edge.quotientCount w j) (quadWeight a u) := by
  obtain ⟨ho,hr,hq⟩ := digits_weight hb hv hj X hX hu
  have hf : affineWeight a u ≤ quadWeight a u := by unfold quadWeight; omega
  have hh : u ≤ quadWeight a u := by unfold affineWeight at hf; omega
  refine all_weight e _ _ _ _ _ _ ?_ (fun i r => (ho i r).trans hf)
    (fun i r => (hr i r).trans hf) hq (fun i => (hl i).trans hh) ?_ t
  · intro i
    have hu' : Y.log2 ≤ u := by unfold scalarBits at hu; omega
    have hi := (Edge.multiplier_bounds hy hj i).2.1
    have hb₁ := (Edge.multiplier_bounds hy hj i).1
    have hpow := ((Nat.log2_self_le (Nat.ne_of_gt hb₁)).trans hi).trans_lt Nat.lt_log2_self
    exact (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)).trans
      (hu'.trans hh)
  · intro i
    exact ⟨(hp i).1.trans hh,(hp i).2.1.trans hh,(hp i).2.2.trans hh⟩

open PaperRate PaperRate.LiftedSearch Normalize Primary TraceCRT.BinaryPT

theorem endpoint_log (D : CurveInput) : (input D).B.log2 ≤ radix D * width D := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (Nat.log2_self_le (input D).hb.pos.ne').trans
  apply (Nat.le_self_pow (input D).hd.ne' _).trans
  rw [capacity,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

def bitBound (B a d : ℕ) := 20*d + 2*(B*a+1) + 2*(100*(a+1)^3*B^2)

theorem bitBound_low : Low (fun p q => bitBound (PaperRate.Admissible.base p q)
    (places q) (PaperRate.dimension q)) := by
  have hB : Low PaperRate.Admissible.base := ⟨7,fun p q hq => radix_bound p hq⟩
  have ha := Low.width_low
  exact (((Low.const 20).mul Low.dim_low).add
    ((Low.const 2).mul ((hB.mul ha).add (Low.const 1)))).add
    ((Low.const 2).mul (((Low.const 100).mul ((ha.add (Low.const 1)).pow 3)).mul (hB.pow 2)))

theorem quadWeight_low {a u : ℕ → ℕ → ℕ} (ha : Low a) (hu : Low u) :
    Low (fun p q => quadWeight (a p q) (u p q)) := by
  have s {f : ℕ → ℕ → ℕ} (hf : Low f) : Low (fun p q => sumWeight (a p q) (f p q)) :=
    (Low.const 1).add (ha.mul (hf.add (Low.const 1)))
  have t := hu.add (Low.const 3)
  have l := (t.add (s ((t.add hu).add (Low.const 1)))).add (Low.const 1)
  exact (l.add (s (s ((t.add (((Low.const 2).mul hu).add (Low.const 4))).add
    (Low.const 1))))).add (Low.const 1)

theorem edge_batch_budget (c h₀ : ℕ) : ∃ s, ∀ (D : CurveInput) (m n j : ℕ),
    let q := bitSpan D.q
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    ∀ {F : Type} [Field F] (unit : List F) (rows : List (List F)) (nodes : List F)
      (e : Fin m ≃ Col (width D)) (w : Word (input D).B (input D).d)
      (v : Pullback.Forms (radix D) (width D)) (ha : 0 < width D) (h : Col (width D) → ℕ)
      (X : Fin (width D) → Formula n)
      (l : Fin (Edge.ordinaryCount w j) → Formula n)
      (p : Fin (Edge.quotientCount w j) → Piece n),
      RepresentsAll ha h w v → j < (schedule w).length →
      n ≤ overhead c q → nodes.length ≤ overhead h₀ q*(input D).B^2 →
      (∀ i, (X i).weight ≤ overhead c q) → (∀ i, (l i).weight ≤ overhead c q) →
      (∀ i, (p i).Small (overhead c q)) →
      (formulaBatch M unit rows (edge (radix_gt_two D) e w j v X l p) nodes).cost ≤
        overhead s q*(input D).B^6 := by
  have hc : Low (fun _ q => overhead c q) := ⟨c,fun _ _ _ => le_rfl⟩
  have hu := bitBound_low.add hc
  have hw := quadWeight_low Low.width_low hu
  obtain ⟨a,ha⟩ := (((Low.const 3).mul Low.width_low).add ((Low.const 4).mul Low.dim_low)).add hw
  obtain ⟨b,hb⟩ := allWeight_budget a
  obtain ⟨s,hs⟩ := formulaBatch_budget b c h₀
  refine ⟨s,fun D m n j {F} _ unit rows nodes e w v hpos h X l p hv hj hn hz hX hl hp =>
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
  apply (edge_weight (radix_gt_two D) e X l p hv hj (input D).hb huu
    (fun i => (hX i).trans hc') (fun i => (hl i).trans hc') hp' t).trans
  have hi : 3*width D+4*(input D).d+quadWeight (width D) u ≤ overhead a q :=
    ha (selector D.presentation.p) q (bitSpan_gt_one _)
  have hm : m = 3*width D-1 := by
    simpa only [Fintype.card_fin,column_count] using Fintype.card_congr e
  have ho := (Edge.counts hj).1
  have hr := (Edge.counts hj).2.1
  apply hb q _ _ _ _ (bitSpan_gt_one _) <;> omega

end ECSolve.FineDigits.Newton.Formula
