import ECSolve.PaperUniformizerCoeffBuildRate

namespace ECSolve.FineDigits.Newton.Formula.Setup
open TraceRead ECIdentity Digits Signed ShortBox.Lifted.Grid
open PaperRate PaperRate.LiftedSearch Normalize Primary TraceCRT.BinaryPT
variable {B Y d a n g m : ℕ} {K : Type*} [Field K]

def axisCount (m g : ℕ) := g*(2*m)+m

def axisOrder (m g : ℕ) : Fin (axisCount m g) ≃ Axis m g :=
  Expand.sumOrder (Expand.prodOrder (Equiv.refl _)
    (Expand.prodOrder finTwoEquiv (Equiv.refl _))) (Equiv.refl _)

def cosetOrder (m g : ℕ) : Fin (2^axisCount m g) ≃ Coset m g :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (axisOrder m g) finTwoEquiv)

def decode (s : Coset m g) :=
  byOrder (axisOrder m g) fun i => (⟨s i,32*(axisCount m g+1)⟩ : Run _)

@[simp] theorem decode_val (s : Coset m g) : (decode s).val = s := by simp [decode]

theorem decode_cost (s : Coset m g) :
    (decode s).cost ≤ tariff (axisCount m g) (32*(axisCount m g+1)) :=
  byOrder_cost _ _ fun _ => le_rfl

variable (hb : 2 < B) (w : Word Y d) (j : Edge.Step w) (ha : 0 < a) (h : Col a → ℕ)
  (q : Fin (Edge.quotientCount w j.val) → Choice g) (A M : ℕ)
  (unit : List K) (rows : List (List K)) (nodes : List K)

def perCoset
    (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m)
    (s : Coset m (2*g)) :=
  let t := decode s
  let b := build hb w j ha h q L A t.val
  let c := formulaBatch M unit rows b.val nodes
  (⟨c.val,t.cost+b.cost+c.cost⟩ : Run _)

def run :=
  let L := layoutRun (Edge.ordinaryCount w j.val) q
  let t := byOrder (cosetOrder _ (2*g)) (perCoset hb w j ha h q A M unit rows nodes L.val)
  (⟨t.val,L.cost+t.cost⟩ : Run _)

theorem run_val (s : Coset (dim (Edge.ordinaryCount w j.val) q) (2*g)) :
    (run hb w j ha h q A M unit rows nodes).val s =
      (formulaBatch M unit rows (gridVector w j (forms B ha h) q
        (layout (Edge.ordinaryCount w j.val) q) A hb s) nodes).val := by
  simp [run,layoutRun,perCoset,build_val]

theorem run_cost {c : ℕ}
    (hc : ∀ s, (perCoset hb w j ha h q A M unit rows nodes
      (layout (Edge.ordinaryCount w j.val) q) s).cost ≤ c) :
    (run hb w j ha h q A M unit rows nodes).cost ≤
      32*(d+1)*(7*d+1)+tariff (2^axisCount (dim (Edge.ordinaryCount w j.val) q) (2*g)) c := by
  have hk := (Edge.counts j.isLt).2.1
  have ho := (Edge.counts j.isLt).1
  have hm := dim_le (Edge.ordinaryCount w j.val) q
  unfold run
  dsimp only
  refine Nat.add_le_add ?_ (byOrder_cost _ _ hc)
  unfold layoutRun
  dsimp only
  gcongr
  omega

theorem perCoset_budget (c h₀ : ℕ) : ∃ s, ∀ (D : CurveInput) (m g A : ℕ),
    let n := bitSpan D.q
    let M := 2*FineDigits.order (input D).B (input D).d (radix D) (width D)
    ∀ {F : Type} [Field F] (unit : List F) (rows : List (List F)) (nodes : List F)
      (w : Word (input D).B (input D).d) (j : Edge.Step w)
      (ha : 0 < width D) (h : Col (width D) → ℕ)
      (q : Fin (Edge.quotientCount w j.val) → Choice g)
      (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m),
      RepresentsAll ha h w (forms (radix D) ha h) → (input D).d*g ≤ 5*ceilSqrt n →
      A.log2 ≤ overhead c n → nodes.length ≤ overhead h₀ n*(input D).B^2 →
      ∀ r, (perCoset (radix_gt_two D) w j ha h q A M unit rows nodes L r).cost ≤
        overhead s n*(input D).B^6 := by
  obtain ⟨a,ha⟩ := layout_bounds c
  obtain ⟨b,hb⟩ := explicit_batch_budget a h₀
  obtain ⟨u,hu⟩ := build_budget c
  have ht (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  have hd := low_tariff (ht a) ((Low.const 32).mul ((ht a).add (Low.const 1)))
  obtain ⟨s,hs⟩ := (hd.add (ht u)).add (ht b)
  refine ⟨s,fun D m g A {F} _ unit rows nodes w j hpos h q L hv hg hA hz r => ?_⟩
  have hm := Signed.dimension q L
  have ho := (Edge.counts j.isLt).1
  have hk := (Edge.counts j.isLt).2.1
  obtain ⟨hn,ht,hw⟩ := ha D m g A (by omega) hg hA
  let n := bitSpan D.q
  have hei : axisCount m (2*g) ≤ overhead a n :=
    (Nat.le_add_left _ (width D)).trans hn
  have hr := grid_weight q L A (gridLabels (width D) m (2*g)) (offset r) (offset_bound r)
  unfold perCoset
  dsimp only
  rw [decode_val,build_val]
  apply le_trans _ (Nat.mul_le_mul_right ((input D).B^6) (hs 0 n (bitSpan_gt_one _)))
  rw [add_mul (_+_) (overhead b n)]
  refine Nat.add_le_add ?_ (hb D _ unit rows nodes w j _ hpos h _ _ _ hv hn hz (fun _ => ht)
    (fun i => (hr.1 i).trans hw) (fun i =>
      ⟨(hr.2 i).1.trans hw,(hr.2 i).2.1.trans hw,(hr.2 i).2.2.trans hw⟩))
  apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (input D).hb.pos _))
  exact Nat.add_le_add ((decode_cost r).trans
    (tariff_mono hei (Nat.mul_le_mul_left _ (Nat.succ_le_succ hei))))
    (hu D m g A w j hpos h q L hv hg hA r)

theorem run_budget (c h₀ : ℕ) : ∃ s, ∀ (D : CurveInput) (g A : ℕ),
    let n := bitSpan D.q
    let M := 2*FineDigits.order (input D).B (input D).d (radix D) (width D)
    ∀ {F : Type} [Field F] (unit : List F) (rows : List (List F)) (nodes : List F)
      (w : Word (input D).B (input D).d) (j : Edge.Step w)
      (ha : 0 < width D) (h : Col (width D) → ℕ)
      (q : Fin (Edge.quotientCount w j.val) → Choice g),
      h (Digits.first ha) = 0 → (∀ i, h i ≤ 6*width D+2) →
      (input D).d*g ≤ 5*ceilSqrt n → A.log2 ≤ overhead c n →
      nodes.length ≤ overhead h₀ n*(input D).B^2 →
      (run (radix_gt_two D) w j ha h q A M unit rows nodes).cost ≤
        overhead s n*(input D).B^6 := by
  obtain ⟨b,hb⟩ := perCoset_budget c h₀
  have ht (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  have hd := ((Low.const 32).mul (Low.dim_low.add (Low.const 1))).mul
    (((Low.const 7).mul Low.dim_low).add (Low.const 1))
  obtain ⟨s,hs⟩ := hd.add (low_tariff (ht 168) (ht b))
  refine ⟨s,fun D g A {F} _ unit rows nodes w j hpos h q hzero hbound hg hA hz => ?_⟩
  let L := layout (Edge.ordinaryCount w j.val) q
  let m := dim (Edge.ordinaryCount w j.val) q
  let n := bitSpan D.q
  have hry : 1 < (input D).B := by
    by_contra! hy
    have he := Nat.pow_le_pow_left hy (input D).d
    rw [capacity,one_pow] at he
    exact (not_lt_of_ge he) ((show 1 < radix D by have := radix_gt_two D; omega).trans_le
      (Nat.le_self_pow hpos.ne' _))
  have hv : RepresentsAll hpos h w (forms (radix D) hpos h) :=
    fun _ _ hw => represents hpos (by have := radix_gt_two D; omega) hry (capacity D).le
      hzero hbound hw
  have hc : 2^axisCount m (2*g) ≤ overhead 168 n := by
    rw [← Fintype.card_fin (2^axisCount m (2*g)),Fintype.card_congr (cosetOrder m (2*g))]
    exact coset_budget j q L (dim_bound n) hg
  apply (run_cost _ _ _ _ _ _ _ _ _ _ _ (hb D m g A unit rows nodes w j hpos h q L hv hg hA hz)).trans
  apply le_trans _ (Nat.mul_le_mul_right ((input D).B^6) (hs 0 n (bitSpan_gt_one _)))
  let Z := (input D).B^6
  have hZ : 0 < Z := pow_pos (input D).hb.pos _
  let H := 32*((input D).d+1)*(7*(input D).d+1)
  change H + (4 + 2^axisCount m (2*g)*(overhead b n*Z+8)) ≤
    (H + (4+overhead 168 n*(overhead b n+8)))*Z
  rw [add_mul H,add_mul 4,mul_assoc (overhead 168 n),add_mul (overhead b n)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hZ)
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ hZ) (Nat.mul_le_mul hc
      (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hZ) _)))

end ECSolve.FineDigits.Newton.Formula.Setup
