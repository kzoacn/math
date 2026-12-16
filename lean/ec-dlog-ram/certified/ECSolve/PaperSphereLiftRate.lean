import ECSolve.PaperSphereLiftCorrect

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits
section
variable {a n Y d g : ℕ}
variable (B : Presentation) (N M s d₀ : ℕ) (hb : 2 < n)
  (w : Digits.Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
  (q : Fin (Edge.quotientCount w j.val) → Choice g) (A : ℕ)
  (u : List B.K) (rows : List (List B.K))

local notation "L₀" => Newton.Formula.Setup.layout (Edge.ordinaryCount w j.val) q
local notation "m₀" => Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q
local notation "N₀" => Free.mass (allLevel A m₀) (2*g) (levels L₀ q)
def sampleWork (d a m g W : ℕ) :=
  tariff (axisCount m (2*g)) (32*(axisCount m (2*g)+1)) +
    tariff (1+Expand.edgeTags a)
      (treeCost d g m W+(12*W+1)*inputCost d a)

theorem compileForms_cost {W : ℕ}
    (hw : ∀ r i, (gridVector w j v q L₀ A hb r i).weight ≤ W) :
    (compileForms B N M s d₀ hb w j v q A u rows).cost ≤
      tariff (1+Expand.edgeTags a) (128*(Expand.edgeSlots a+1)*(M+1)^2) +
        32*(d+1)*(m₀+1) +
        tariff (2^axisCount m₀ (2*g)) (sampleWork d a m₀ g W +
          work B.degree B.p.log2 N.log2 s W M d₀ a (axes a m₀ (2*g))) := by
  unfold compileForms
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (load_cost ..) ?_) (byOrder_cost _ _ ?_)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Edge.counts j.isLt).2.1 _))
  intro r
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (decode_cost r) (byOrder_cost _ _ ?_)) ?_
  · intro i
    simp only [Setup.assemble,layoutRun,decode_val]
    have h := ((gridVector w j v q L₀ A hb r i).work_bound).trans (Nat.mul_le_mul_left _ (hw r i))
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _))
  · simp only [byOrder_val,Setup.assemble,layoutRun,decode_val]
    exact table_cost _ _ _ _ _ _ _ (hw r)
end

open Normalize
private theorem sample_low {d a g m u : ℕ → ℕ → ℕ} (hd : Low d) (ha : Low a)
    (hg : Low g) (hm : Low m) (hu : Low u) :
    Low (fun p n => sampleWork (d p n) (a p n) (m p n) (g p n) (u p n)) := by
  have a' := ha.add (Low.const 1)
  have d' := hd.add (Low.const 1)
  have x := (Low.const 3).mul ha
  have y := x.mono (g := fun p n => 3*a p n-1) (fun _ _ _ => Nat.sub_le ..)
  have arg := ((Low.const 128).mul d').mul d'
  have coord := (((Low.const 128).mul a').mul a').mul a'
  have adjust := (Low.const 64).mul (x.add (Low.const 1))
  have form := (arg.add (low_tariff y coord)).add adjust
  have f := form.add adjust
  have ext := ((((f.add (low_tariff hd f)).add f).add
    (low_tariff ((Low.const 2).mul hd) f)).add ((Low.const 64).mul d'))
  have col := low_tariff y (low_sample ha (form.add (Low.const 8)))
  have base := ((low_tariff ((Low.const 4).mul hd) col).add (low_tariff hd col)).add
    (low_tariff (x.add (x.pow 2)) (low_sample ha ext))
  have t := ((((Low.const 128).mul (arg.add (Low.const 1))).mul
    (hg.add (Low.const 1))).mul (hm.add (Low.const 1))).mul d'
  have tags := ((Low.const 3).add ((Low.const 3).mul y)).add ((Low.const 2).mul (y.pow 2))
  have axes := (((Low.const 2).mul hg).mul ((Low.const 2).mul hm)).add hm
  have k := ((Low.const 12).mul hu).add (Low.const 1)
  exact (low_tariff axes ((Low.const 32).mul (axes.add (Low.const 1)))).add
    (low_tariff ((Low.const 1).add tags) ((t.mul k).add (k.mul base)))

private theorem sample_mono {m g U d a W : ℕ} (hd : d ≤ U) (ha : a ≤ U)
    (hm : m ≤ U) (hg : g ≤ U) (hw : W ≤ U) :
    sampleWork d a m g W ≤ sampleWork U U U U U := by
  unfold sampleWork tariff treeCost axisCount overheadPerNode inputCost Expand.edgeTags
  unfold colCost sampleCost extCost expCost formCost argCost coordCost
  unfold tariff
  gcongr

private theorem overhead_low (k : ℕ) : Low (fun _ n => overhead k n) :=
  ⟨k,fun _ _ _ => le_rfl⟩

theorem compileForms_uniform (k : ℕ) :
    ∃ b, ∀ {a n Y Z d g : ℕ} (B : Presentation) (p M s d₀ : ℕ) (hb : 2 < n)
      (w : Digits.Word Z d) (j : Edge.Step w) (v : Pullback.Forms n a)
      (q : Fin (Edge.quotientCount w j.val) → Choice g) (A : ℕ)
      (u : List B.K) (rows : List (List B.K)),
      let U := overhead k p
      let m := Setup.dim (Edge.ordinaryCount w j.val) q
      let L := Setup.layout (Edge.ordinaryCount w j.val) q
      let N := Free.mass (allLevel A m) (2*g) (levels L q)
      1 < p → 0 < Y → B.degree ≤ U → B.p.log2 ≤ U → d ≤ U → a ≤ U →
      A ≤ U → m ≤ U → 2*g ≤ U → s ≤ U → axes a m (2*g) ≤ U →
      2^axisCount m (2*g) ≤ U →
      (∀ r i, (gridVector w j v q L A hb r i).weight ≤ U) →
      M+1 ≤ U*Y^2 → d₀+1 ≤ U*Y^2 →
      (compileForms B N M s d₀ hb w j v q A u rows).cost ≤ overhead b p*Y^6 := by
  obtain ⟨r,hr⟩ := work_uniform k
  have t := overhead_low k
  have i := Low.const 1
  have z := ((Low.const 3).mul t).mono (g := fun _ p => 3*overhead k p-1)
    (fun _ _ _ => Nat.sub_le ..)
  have tags := ((Low.const 3).add ((Low.const 3).mul z)).add ((Low.const 2).mul (z.pow 2))
  have slots := i.add ((Low.const 2).mul tags)
  have l := low_tariff (i.add tags) (((Low.const 128).mul (slots.add i)).mul (t.pow 2))
  have c := ((Low.const 32).mul (t.add i)).mul (t.add i)
  obtain ⟨b,hb⟩ := (l.add c).add (low_tariff t
    ((sample_low t t t t t).add (overhead_low r)))
  refine ⟨b,?_⟩
  intro a n Y Z d g B p M s d₀ h₂ w j v q A u rows U m L N hp hy hr₁ hp₁ hd ha hA hm hg hs
    hx hc hw hM he
  have h₁ := hr hp hy hr₁ hp₁ ((mass_bits (levels L q)).trans (liftBits_mono hA hm hg))
    hs (le_refl U) ha hx hM he
  apply (compileForms_cost B N M s d₀ h₂ w j v q A u rows hw).trans
  apply le_trans _ (Nat.mul_le_mul_right (Y^6) (hb 0 p hp))
  dsimp only
  rw [add_mul (_+_) (tariff ..),add_mul (tariff ..)]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · have ht : Expand.edgeTags a ≤ Expand.edgeTags U := by unfold Expand.edgeTags; gcongr
    have hl : Expand.edgeSlots a ≤ Expand.edgeSlots U := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ ht) _
    refine (tariff_mono (Nat.add_le_add_left ht 1)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.add_le_add_right hl 1))
        (Nat.pow_le_pow_left hM 2))).trans (scale_fixed _ (pow_pos hy 6) ?_)
    rw [mul_pow,← pow_mul,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide))
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hy 6))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hd _))
      (Nat.add_le_add_right hm _)
  · refine (tariff_mono hc le_rfl).trans (scale_fixed _ (pow_pos hy 6) ?_)
    rw [add_mul]
    exact Nat.add_le_add ((sample_mono hd ha hm (by omega) le_rfl).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hy 6))) h₁

end ECSolve.ShortBox.Teich.RAM
