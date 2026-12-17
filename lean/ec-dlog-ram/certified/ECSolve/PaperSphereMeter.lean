import ECSolve.PaperSphereStages

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed TraceRead TraceCRT.BinaryPT Finset Newton.Formula

abbrev Meter (T : CurveInput) :=
  (j : Edge.Step (word T)) →
  (r : Fin (Edge.quotientCount (word T) j.val) → Choice (depth T)) →
  ℕ → ℕ → ℕ →
  SphereGrid.Bases T (Setup.dim (Edge.ordinaryCount (word T) j.val) r) → ℕ

def Meter.Fits {T : CurveInput} (f : Meter T) (k s : ℕ) :=
  ∀ j r lo hi J b, 2 < bitSpan T.q → hi ≤ 2^bitSpan T.q →
    J ≤ radius (radix T) (width T) →
    let n := bitSpan T.q
    (degree T+1)*f j r lo hi J b ≤ overhead k n*Y n^6*PaperRate.windows s (dimension n) n

theorem windows_mono {r s n : ℕ} (hn : 1 < n) (h : r ≤ s) :
    PaperRate.windows r (dimension n) n ≤ PaperRate.windows s (dimension n) n := by
  have hc : 0 < Nat.clog 2 n := by
    by_contra! he
    have hh := Nat.le_pow_clog (by decide : 1 < 2) n
    rw [show Nat.clog 2 n = 0 by omega,pow_zero] at hh
    omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pow_pos hc _) h)

theorem meter_add {f g : ∀ T : CurveInput, Meter T} {a b s t : ℕ}
    (hf : ∀ T, Meter.Fits (f T) a s) (hg : ∀ T, Meter.Fits (g T) b t) :
    ∃ k, ∀ T, Meter.Fits (T := T)
      (fun j r lo hi J x => f T j r lo hi J x + g T j r lo hi J x) k (max s t) := by
  have h (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  obtain ⟨k,hk⟩ := (h a).add (h b)
  refine ⟨k,?_⟩
  intro T j r lo hi J x hn hl hj n
  have hn' := bitSpan_gt_one T.q
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hk 0 n hn')))
  dsimp only
  rw [mul_add,add_mul (overhead a n),add_mul (overhead a n * _)]
  exact Nat.add_le_add ((hf T j r lo hi J x hn hl hj).trans
    (Nat.mul_le_mul_left _ (windows_mono hn' (le_max_left ..))))
    ((hg T j r lo hi J x hn hl hj).trans
      (Nat.mul_le_mul_left _ (windows_mono hn' (le_max_right ..))))

noncomputable def metered (T : CurveInput) (f : Meter T) : Accounting T := fun C U lo hi J =>
  let data := tables T U (prepare T C U).val
  ⟨∑ ε : Degree.Signs (width T), ∑ j : Edge.Step (word T),
    ∑ r : Fin (Edge.quotientCount (word T) j.val) → Choice (depth T),
      ∑ i : Fin (degree T+1), f j r lo hi J (data ε j r i),[]⟩

theorem meter_budget {f : ∀ T : CurveInput, Meter T} {a s : ℕ}
    (hf : ∀ T, Meter.Fits (f T) a s) :
    ∃ k, ∀ T, SampleBound T (metered T (f T)) k s := by
  obtain ⟨k,hk⟩ := RAM.branch_sum a
  refine ⟨k,?_⟩
  intro T C u lo hi J _ hhi hj
  have hn : 2 < bitSpan T.q := by unfold bitSpan; omega
  have hl : hi ≤ 2^bitSpan T.q := by
    rw [bitSpan,pow_add]
    have h := Nat.le_pow_clog (by decide : 1 < 2) T.q
    have hp : 0 < 2^Nat.clog 2 T.q := by positivity
    have hm := oddModulus_le T
    omega
  simp only [metered,Batch.work,List.map_nil,List.sum_nil,Nat.add_zero]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  apply hk
  intro ε j r
  let U := Columns.prepare C (radix T) (width_pos T) u
  let data := tables T U (prepare T C U).val
  let F := fun i => f T j r lo hi J (data ε j r i)
  obtain ⟨i,_,hm⟩ := exists_max_image univ F univ_nonempty
  apply (sum_le_sum (s := univ) fun z hz => hm z hz).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc]
  exact hf T j r lo hi J _ hn hl hj

end ECSolve.FineDigits.Sphere
