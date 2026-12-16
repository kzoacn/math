import ECSolve.PaperQuotientSplitNewtonOuter
import ECSolve.PaperQuotientSplitOuterRate
import ECSolve.PaperReadout

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity ShortBox Lifted Grid Primary Newton.Formula Digits PaperRate TraceCRT.BinaryPT
open Filter Finset

variable {A m D n a g : ℕ → ℕ → ℕ}

theorem low_limit (hn : Low n) (ha : Low A) (hm : Low m) (hd : Low D) :
    Low (fun p q => limit (n p q) (A p q) (m p q) (D p q)) := by
  have hh : Low (fun p q => cutoff (A p q) (m p q)) :=
    (((Low.const 4).mul hm).mul (((ha.pow 2).add (Low.const 1)).pow 2)).mono fun _ _ _ =>
      Nat.div_le_self _ _
  refine (hn.add (hh.add (low_radius ha hm hd))).mono ?_
  intro p q _
  unfold limit
  exact max_le (Nat.le_add_right _ _) ((max_le
    ((Nat.sqrt_le_self _).trans (Nat.le_add_right _ _))
    ((Nat.sqrt_le_self _).trans (Nat.le_add_left _ _))).trans (Nat.le_add_left _ _))

theorem low_tagCard (ha : Low a) : Low (fun p q => Fintype.card (Edge.Tag (a p q))) := by
  have hs := ((Low.const 3).mul ha).mono (g := fun p q => 3*a p q-1)
    (fun _ _ _ => Nat.sub_le _ _)
  refine (((Low.const 3).add ((Low.const 3).mul hs)).add
    ((Low.const 2).mul (hs.pow 2))).mono ?_
  intro p q _
  rw [← Fintype.card_congr (Expand.tagOrder _),Fintype.card_fin]
  exact le_rfl

theorem heightLimit_low (hn : Low n) (hw : Low a) (ha : Low A) (hm : Low m)
    (hg : Low g) (hd : Low D) (k : ℕ) :
    ∃ j, ∀ p q, 1 < q → ∀ M Y : ℕ,
      M ≤ overhead k q * Y^2 → (A p q ^ 2+1)^g p q ≤ overhead k q * Y →
      heightLimit (n p q) M (a p q) (A p q) (m p q) (g p q) (D p q) ≤
        overhead j q * Y^2 := by
  have ht := (low_tagCard hw).add (Low.const 1)
  have hx := hw.add ((((Low.const 2).mul hg).mul ((Low.const 2).mul hm)).add hm)
  have hb := (hx.add (hx.mul hx)).add (Low.const 1)
  have hl := (Low.const 3).mul (((low_limit hn ha hm hd).pow 2).add (Low.const 2))
  have ho : Low (fun _ q => overhead k q) := ⟨k,fun _ _ _ => le_rfl⟩
  obtain ⟨j,hj⟩ := (((ho.pow 2).mul (low_outerFactor ha hm hd)).add
    (ht.mul (hb.mul (hl.mul ho))))
  refine ⟨j,fun p q hq M Y hM hY => ?_⟩
  unfold heightLimit Newton.bound
  apply le_trans _ (Nat.mul_le_mul_right (Y^2) (hj p q hq))
  dsimp only
  rw [add_mul _ _ (Y^2)]
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hY 2)).trans
    rw [mul_pow,mul_right_comm]
  · rw [mul_assoc _ _ (Y^2),mul_assoc _ _ (Y^2),mul_assoc _ _ (Y^2)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM))

theorem geometric_room (k : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ (B : Presentation), B.q = q → ∀ N,
      N ≤ overhead k (bitSpan q) * radixY (PaperRate.dimension (bitSpan q)) (bitSpan q)^2 →
      ∃ x : B.K, Geometric.choose B N = some x ∧
        (∀ i : Fin (N+1), Geometric.node x i.val ≠ 0) ∧
        Function.Injective (fun i : Fin (N+1) => Geometric.node x i.val) := by
  filter_upwards [axis_room k] with q hq
  intro B he N hn
  have hl : N ≤ axis k (bitSpan q) := hn.trans
    (Nat.mul_le_mul_left _ (by rw [show 4 = 2*2 by decide,pow_mul]; exact Nat.le_self_pow (by decide) _))
  obtain ⟨x,hx,h0,hs⟩ := Geometric.choose_correct (N := N) B (by
    rw [he]
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left hl 2) _).trans hq)
  refine ⟨x,hx,fun i => inv_ne_zero (pow_ne_zero _ h0),fun i j hij => Fin.ext ?_⟩
  exact hs (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) (inv_injective hij)

end ECSolve.FineDigits.Signed.Compress
