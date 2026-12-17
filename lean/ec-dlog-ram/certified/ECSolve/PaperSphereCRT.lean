import ECSolve.PaperSphereCRTBounds
namespace ECSolve.FineDigits.SphereCRT
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {A g m Y d a : ℕ}

theorem fits : ∃ k, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m),
    Fits (oddInput T).presentation w j r L (Sphere.A T) (radix T) (width T) (Sphere.top T)
      (overhead k (bitSpan T.q)) := by
  obtain ⟨k,hk⟩ := Sphere.limits
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have hh : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  obtain ⟨u,hu⟩ := hn.add hh
  obtain ⟨b,hb⟩ := cap_uniform u
  refine ⟨b,?_⟩
  intro T w j r m L
  have hn' := bitSpan_gt_one T.q
  have hx : bitSpan T.q + overhead k (bitSpan T.q) ≤ overhead u (bitSpan T.q) := hu 0 _ hn'
  have h₁ := (Nat.le_add_left _ _).trans hx
  have h₂ := (Nat.le_add_right _ _).trans hx
  have hm := Signed.dimension r L
  have ho := (Edge.counts j.isLt).1
  have hc := (Edge.counts j.isLt).2.1
  have hm' : m ≤ 7*(input T).d := by omega
  obtain ⟨hn,hw,hA,hD,hg,ht,_⟩ := hk T
  obtain ⟨hr,hp⟩ := RAM.input_size T
  exact fits_of_cap _ _ _ _ _ _ _ _ _ (hb hn' (hn.trans h₁) (hw.trans h₁) (hA.trans h₁)
    (hm'.trans (hD.trans h₁)) (ht.trans h₁) (hg.trans h₁) (hr.trans h₂) (hp.trans h₂))


/-- The outer node loop contributes the separate Y² factor. -/
theorem phase_count : ∃ k, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m),
    let s := primes (oddInput T).presentation w j r L (Sphere.A T) (radix T) (width T) (Sphere.top T)
    (Sphere.degree T+1) * (∑ ℓ ∈ s, ℓ*(ℓ-1)) ≤
      overhead k (bitSpan T.q) * Sphere.Y (bitSpan T.q)^2 := by
  obtain ⟨a,ha⟩ := fits
  obtain ⟨b,hb⟩ := Sphere.degree_bound
  have hh : Low (fun _ n => overhead b n) := ⟨b,fun _ _ _ => le_rfl⟩
  obtain ⟨c,hc⟩ := hh.add (Low.const 1)
  refine ⟨c+a,?_⟩
  intro T w j r m L s
  let n := bitSpan T.q
  have he : overhead b n + 1 ≤ overhead c n := hc 0 n (bitSpan_gt_one _)
  have hy : 0 < Sphere.Y n := by exact pow_pos (Nat.succ_pos _) _
  have hd : Sphere.degree T+1 ≤ overhead c n * Sphere.Y n^2 := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ he)
    rw [add_mul,one_mul]
    exact Nat.add_le_add (hb T) (pow_pos hy 2)
  refine (Nat.mul_le_mul hd (ha T w j r L).phases).trans_eq ?_
  unfold overhead
  rw [pow_add]
  exact mul_right_comm _ _ _

end ECSolve.FineDigits.SphereCRT
