import ECSolve.PaperSphereLiftRecover

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset ECIdentity FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits

def rebuildWork (r p l d cap D : ℕ) :=
  parameterWork r l + tariff d (projectionWork r D) +
    32*scalarWork r p l 0 0*d*(d+cap)

theorem rebuild_low {u l : ℕ → ℕ → ℕ} (hu : Low u) (hl : Low l) :
    Low (fun i q => rebuildWork (u i q) (u i q) (l i q) (u i q) (u i q) (u i q)) := by
  have x := hu.add (Low.const 1)
  have y := hl.add (Low.const 1)
  have p := ((Low.const 128).mul x).mul (y.pow 2)
  have f := ((Low.const 4096).mul (x.pow 4)).mul
    ((((Low.const 1).add ((x.mul y).mul x)).add (Low.const 0)).add (Low.const 0))
  have r := ((Low.const 128).mul (x.pow 2)).mul x
  exact (p.add (low_tariff hu r)).add ((((Low.const 32).mul f).mul hu).mul (hu.add hu))

theorem rebuild_estimate (B : Presentation) (N : ℕ) {d : ℕ} (η : Fin (d+1) → B.K)
    (D cap : ℕ) (x : Fin (d+1) → Word) {U V Y : ℕ} (hy : 0 < Y)
    (hr : B.degree ≤ U) (hp : B.p.log2 ≤ U) (hl : N.log2 ≤ V)
    (hd : d+1 ≤ U*Y^2) (hm : cap ≤ U*Y^2) (hD : D ≤ U) :
    (rebuild B N η D cap x).cost ≤ rebuildWork U U V U U U * Y^4 := by
  apply (rebuild_cost ..).trans
  have h₄ := pow_pos hy 4
  have h₂ : Y^2 ≤ Y^4 := Nat.pow_le_pow_right hy (by decide)
  unfold rebuildWork interpolationWork
  rw [add_mul (_+_) (_*_),add_mul (parameterWork ..)]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · apply le_trans _ (Nat.le_mul_of_pos_right _ h₄)
    unfold parameterWork
    gcongr
  · unfold tariff
    rw [add_mul 4]
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _ h₄) ?_
    rw [mul_right_comm]
    unfold projectionWork
    have h := hd.trans (Nat.mul_le_mul_left U h₂)
    gcongr
  · have hx : d+cap+1 ≤ (U+U)*Y^2 := by rw [add_mul]; omega
    rw [show Y^4 = Y^2*Y^2 by ring,← mul_assoc, mul_right_comm _ (U+U),mul_assoc _ _ (Y^2),
      mul_assoc _ _ (Y^2)]
    unfold scalarWork
    gcongr

theorem rebuild_budget : ∃ k, ∀ (T : CurveInput)
    (w : Digits.Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m),
    let B := (oddInput T).presentation
    let N := Free.mass (allLevel (Sphere.A T) m) (2*Sphere.depth T) (levels L r)
    let D := auxDegree B (Sphere.size T) (LiftedSearch.width T) (Sphere.A T) m
      (Sphere.top T) (Sphere.depth T)
    ∀ (η : Fin (Sphere.degree T+1) → B.K) (x : Fin (Sphere.degree T+1) → Word),
      (rebuild B N η D (Sphere.truncation T+1) x).cost ≤
        overhead k (bitSpan T.q)*Sphere.Y (bitSpan T.q)^4 := by
  obtain ⟨c,hc⟩ := SphereCRT.fits
  obtain ⟨d,hd⟩ := Sphere.degree_bound
  obtain ⟨t,ht⟩ := Sphere.limits
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have h (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  obtain ⟨u,hu⟩ := (((hn.add (h c)).add (h d)).add ((Low.const 2).mul (h t))).add (Low.const 1)
  obtain ⟨k,hk⟩ := rebuild_low (h u) (low_bits (h u))
  refine ⟨k,?_⟩
  intro T w j r m L B N D η x
  let n := bitSpan T.q
  have hn' : 1 < n := bitSpan_gt_one _
  have hy : 0 < Sphere.Y n := pow_pos (Nat.succ_pos _) _
  have hU : n+overhead c n+overhead d n+2*overhead t n+1 ≤ overhead u n := hu 0 n hn'
  obtain ⟨hr,hp⟩ := input_size T
  have hdeg := (hc T w j r L).degree
  obtain ⟨_,_,hA,hm,hg,_,hM,_⟩ := ht T
  have hdim := Signed.dimension r L
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  have hc' {z b : ℕ} (hz : z ≤ b*Sphere.Y n^2) (hb : b+1 ≤ overhead u n) :
      z+1 ≤ overhead u n*Sphere.Y n^2 := by
    apply le_trans _ (Nat.mul_le_mul_right _ hb)
    rw [add_mul,one_mul]
    exact Nat.add_le_add hz (pow_pos hy 2)
  apply le_trans _ (Nat.mul_le_mul_right _ (hk 0 n hn'))
  have hnu : n ≤ overhead u n := by omega
  refine rebuild_estimate B N η D _ x hy (hr.trans hnu) (hp.trans hnu)
    ((mass_bits _).trans (liftBits_mono ?_ ?_ ?_)) (hc' (hd T) ?_) (hc' hM ?_)
    (hdeg.trans ?_)
  all_goals unfold n at *; omega

end ECSolve.ShortBox.Teich.RAM
