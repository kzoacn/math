import ECSolve.PaperSphereLiftRate
import ECSolve.PaperSphereParameters

namespace ECSolve.FineDigits.Newton.Formula.Setup.SphereTree
open ECIdentity Joint Digits Finset Signed ShortBox.Lifted.Grid
attribute [local instance] Pullback.colOrder
variable {B a n Y d j : ℕ} {ha : 0 < a} {h : Col a → ℕ} {w : Word Y d}
  {v : Pullback.Forms B a}

private theorem coordBits {f : Col a → ℤ} (hf : (∑ i, |f i|) ≤ Pullback.Hbound B a)
    (Y d : ℕ) (i : Col a) : (f i).natAbs ≤ 2^scalarBits Y d B a := by
  have hi : |f i| ≤ Pullback.Hbound B a :=
    (single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hf
  rw [← Int.natCast_natAbs,Pullback.Hbound,Int.ofNat_le] at hi
  apply hi.trans
  refine le_trans (b := scalarBits Y d B a) ?_ Nat.lt_two_pow_self.le
  unfold scalarBits
  omega

theorem external_bits (hv : BoundedForms ha h w v) (hj : j < (schedule w).length)
    (i : Fin (Edge.labelCount a)) (z : Word B a) :
    (externalForm w j v 0 i z).natAbs ≤ 2^scalarBits Y d B a := by
  have hb := (Nat.zero_le _).trans_lt (z ⟨0,ha⟩).isLt
  have hd : 0 < d := by
    by_contra! he
    have : d = 0 := by omega
    subst d
    simp [schedule] at hj
  have hy := (Nat.zero_le _).trans_lt (w ⟨0,hd⟩).isLt
  have tb (i) : |FineDigits.external w v z j i| ≤ budget Y d B ha i :=
    external_le hj (fun _ _ hm => (hv _ _ hm).2.1 z) (Pullback.coordinateLimit_sum ha hb) i
  have eb : |externalForm w j v 0 i z| ≤ budget Y d B ha (Edge.label a i) := by
    simp only [externalForm,Pi.zero_apply,add_zero]
    exact tb _
  have hp (i) (_ : i ∈ univ) : 0 ≤ budget Y d B ha i :=
    (abs_nonneg _).trans (tb i)
  have hu := ((eb).trans (single_le_sum hp (mem_univ _))).trans
    (budget_sum d ha hb hy)
  rw [← Int.natCast_natAbs,Pullback.Hbound] at hu
  norm_cast at hu
  apply hu.trans
  rw [scalarBits,pow_add,pow_add,mul_comm 2 (Y.log2+1),pow_mul 2 (Y.log2+1),
    mul_comm 2 (100*_ * _),pow_mul 2 (100*_ * _) 2]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_left Nat.lt_log2_self.le _)) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem digits_weight (hb : 2 < B) (hv : BoundedForms ha h w v) (hj : j < (schedule w).length)
    (X : Fin a → Formula n) {u : ℕ} (hx : ∀ i, (X i).weight ≤ u) (hu : scalarBits Y d B a ≤ u) :
    (∀ i r, (ordinaryDigits hb w j v X i r).weight ≤ affineWeight a u) ∧
    (∀ i r, (quotientDigits hb w j v X i r).weight ≤ affineWeight a u) ∧
    (∀ i, (externalDigits hb w j v X i).weight ≤ quadWeight a u) := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  exact ⟨fun i r => affine_weight hb (fun z =>
      (coordBits ((hv _ _ (Edge.ordinary_admissible w j i)).2.2 z) Y d r).trans hh) X hx,
    fun i r => affine_weight hb (fun z =>
      (coordBits ((hv _ _ (Edge.quotient_admissible hj i)).2.2 z) Y d r).trans hh) X hx,
    fun i => quad_weight hb (fun z => (external_bits hv hj i z).trans hh) X hx⟩

theorem explicit_weight (hb : 2 < B) (j : Edge.Step w)
    (X : Fin a → Formula n) (l : Fin (Edge.ordinaryCount w j.val) → Formula n)
    (p : Fin (Edge.quotientCount w j.val) → Piece n)
    (hv : BoundedForms ha h w v) (hy : Odd Y)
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
theorem sphereBits : Low (fun p q => bitBound (Sphere.alphabet (PaperRate.Admissible.base p q)
    (places q)) (places q) (PaperRate.dimension q)) := by
  have hB := Sphere.alphabet_low
  have ha := Low.width_low
  exact (((Low.const 20).mul Low.dim_low).add
    ((Low.const 2).mul ((hB.mul ha).add (Low.const 1)))).add
    ((Low.const 2).mul (((Low.const 100).mul ((ha.add (Low.const 1)).pow 3)).mul (hB.pow 2)))

theorem grid_weight_budget (c : ℕ) : ∃ b, ∀ (D : CurveInput) (m g A : ℕ),
    let n := bitSpan D.q
    ∀ (w : Word (input D).B (input D).d) (j : Edge.Step w)
      (ha : 0 < width D) (h : Col (width D) → ℕ)
      (q : Fin (Edge.quotientCount w j.val) → Choice g)
      (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m),
      BoundedForms ha h w (Sphere.forms (radix D) ha h) → (input D).d*g ≤ 5*ceilSqrt n →
      A.log2 ≤ overhead c n → ∀ r i,
      (gridVector w j (Sphere.forms (radix D) ha h) q L A (Sphere.size_gt D) r i).weight ≤
        overhead b n := by
  obtain ⟨l,hl⟩ := layout_bounds c
  have hc : Low (fun _ n => overhead l n) := ⟨l,fun _ _ _ => le_rfl⟩
  have hw := quadWeight_low Low.width_low (sphereBits.add hc)
  obtain ⟨a,ha⟩ := (((Low.const 3).mul Low.width_low).add ((Low.const 4).mul Low.dim_low)).add hw
  obtain ⟨b,hb⟩ := allWeight_budget a
  refine ⟨b, fun D m g A w j hpos h q L hv hg hA r i => ?_⟩
  have hm := Signed.dimension q L
  have ho := (Edge.counts j.isLt).1
  have hk := (Edge.counts j.isLt).2.1
  obtain ⟨_,ht,hw⟩ := hl D m g A (by omega) hg hA
  let n := bitSpan D.q
  let u := bitBound (Sphere.size D) (width D) (input D).d + overhead l n
  have huu : scalarBits (input D).B (input D).d (Sphere.size D) (width D) ≤ u := by
    have := (endpoint_log D).trans (Nat.mul_le_mul_right _ (Sphere.large (width_pos D)))
    unfold u Sphere.size
    unfold scalarBits bitBound
    omega
  have hc' : overhead l n ≤ u := Nat.le_add_left _ _
  have hs := grid_weight q L A (gridLabels (width D) m (2*g)) (offset r) (offset_bound r)
  unfold gridVector
  apply (explicit_weight (Sphere.size_gt D) j (digitLabels (width D) m (2*g)) (gridOrd q L A (gridLabels (width D) m (2*g)) (offset r)) (gridPiece q L A (gridLabels (width D) m (2*g)) (offset r)) hv (input D).hb huu
    (fun _ => ht.trans hc') (fun i => (hs.1 i).trans (hw.trans hc')) (fun i =>
      ⟨(hs.2 i).1.trans (hw.trans hc'),(hs.2 i).2.1.trans (hw.trans hc'),
        (hs.2 i).2.2.trans (hw.trans hc')⟩) i).trans
  have hi : 3*width D+4*(input D).d+quadWeight (width D) u ≤ overhead a n :=
    ha (selector D.presentation.p) n (bitSpan_gt_one _)
  apply hb n _ _ _ _ (bitSpan_gt_one _) <;> omega

end ECSolve.FineDigits.Newton.Formula.Setup.SphereTree
