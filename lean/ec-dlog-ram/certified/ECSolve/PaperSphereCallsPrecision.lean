import ECSolve.PaperSphereCallsWidth
namespace ECSolve.FineDigits.SphereGrid
open PaperRate TraceCRT.BinaryPT PaperRate.LiftedSearch Primary ShortBox Lifted
open ECIdentity Digits Finset
variable {n x i : ℕ}

theorem linear_poly (hn : 1 < n) (i : ℕ) : PolyAt n (i+1) (i*n) :=
  (PolyAt.const hn i).times (show PolyAt n 1 n by simp [PolyAt])

theorem RangeAt.logarithm (h : RangeAt n i x) (hn : 1 < n) :
    PolyAt n (i+(5+1)) (Nat.clog 2 x) := by
  have hd : PolyAt n 5 (dimension n) := (linear_poly hn 4).smaller
    ((dim_bound _).trans (Nat.mul_le_mul_left 4 (ceilSqrt_le_iff.mpr (Nat.le_self_pow (by decide) _))))
  have hl : PolyAt n 1 (Nat.clog 2 n) := by
    rw [PolyAt,pow_one]
    exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact ((PolyAt.const hn i).times (hd.times hl)).smaller (Nat.clog_le_of_le_pow h)

theorem precision_bound (u : ℕ) : ∃ k, ∀ (D : CurveInput) {m J ℓ : ℕ} (l : Level (Sphere.A D) m)
    (w : Word (input D).B (input D).d) (j : Edge.Step w),
    m ≤ 7*(input D).d → J ≤ Sphere.radius (radix D) (LiftedSearch.width D) →
    ℓ ≤ overhead u (bitSpan D.q) →
    let n := bitSpan D.q
    let V := Signed.radius (Sphere.A D) m (Sphere.top D)
    let M := precisionBits l V J (radix D) (LiftedSearch.width D) (2*Sphere.depth D) ℓ
    let t := bits (Sphere.A D) m V J (2*Sphere.depth D) (LiftedSearch.width D)
    PolyAt n k (M+t+(Edge.quotientCount w j.val+1)+32) := by
  obtain ⟨a,ha⟩ := Sphere.limits
  obtain ⟨b,hb⟩ := sizes a
  obtain ⟨c,hc⟩ := periods_bound
  refine ⟨?_,?_⟩
  swap
  intro D m J ℓ l w j hm hJ hℓ n V M t
  have hn : 1 < n := bitSpan_gt_one _
  obtain ⟨hS,_,hA,hD,_,ht,_,_⟩ := ha D
  have hv := hb hn hA (hm.trans hD) ht
  have hz := RangeAt.small hn hv
  have h1 := RangeAt.const hn 1
  have h2 := RangeAt.const hn 2
  have hJ' : J ≤ Sphere.size D := by unfold Sphere.size Sphere.alphabet; omega
  have hS' := RangeAt.small hn hS
  have h3 := (hz.plus hn (hS'.mono hJ')).mono
    (y:=scale (Sphere.A D) m V J) (by unfold scale V; omega)
  have hs := (h2.times (h3.plus hn h1)).logarithm hn
  have hr := (h2.times ((hz.mono (y:=Grid.rad (Sphere.A D) m V) (by
    unfold Grid.rad V
    exact max_le ((Nat.sqrt_le_self _).trans (by omega)) ((Nat.sqrt_le_self _).trans (by omega)))).plus hn h1)).logarithm hn
  have hq := (RangeAt.small hn hℓ).logarithm hn
  have hsqrt : ceilSqrt n ≤ n := ceilSqrt_le_iff.mpr (Nat.le_self_pow (by decide) _)
  have hd : (input D).d ≤ 4*n := (dim_bound _).trans (Nat.mul_le_mul_left 4 hsqrt)
  have hwidth : LiftedSearch.width D ≤ 5*n := (places_bound hn).trans (Nat.mul_le_mul_left 5 hsqrt)
  have hdim := (linear_poly hn 28).smaller (b:=m) (by omega)
  have hdg := (linear_poly hn 5).smaller (b:=Sphere.depth D) ((ceilQuot_le (ceilSqrt n) (input D).d).trans (by omega))
  have hdw := (linear_poly hn 5).smaller hwidth
  have hdc := (linear_poly hn 4).smaller ((Edge.counts j.isLt).2.1.trans hd)
  have P := PolyAt.const hn
  have hg := (P 2).times hdg
  have hx := (((P 2).times hg).plus (P 1) hn).times hdim
  have hbits := hs.times (hdw.plus hx hn)
  have hw := ((hS'.logarithm hn).times hdw).plus ((hr.times hx).plus (hq.times hg) hn) hn
  have hp := (((P 10).plus ((P 2).times hq) hn).plus (hw.times (((P 2).times (P 1)).logarithm)) hn)
  let z := scales (Grid.reduced l ℓ) V J (2*Sphere.depth D)
  have hy := (RangeAt.grouped D).mono (Admissible.grouped_bounds (selector D.presentation.p) _).1
  have hcount := ((RangeAt.small hn (le_refl (overhead c n))).times
    ((hy.times hy).times (hy.times hy))).mono (y:=Fintype.card (Damping.Frequency z)) (by
      rw [periods_eq]
      simpa only [Sphere.Y,show (4:ℕ) = 2+2 by decide,pow_add,sq] using hc D hm hJ)
  have hf := hcount.logarithm hn
  have hl := hg.plus (P 2) hn
  have hu := (((hp.plus hbits hn).plus (hl.times hq) hn).plus (P 12) hn)
  have hweight := (hl.times (hf.plus (hq.plus ((P 5).times hu) hn) hn)).smaller
    (b:=Damping.weightBits z (Damping.precision (2*Sphere.depth D+2)
      (targetBits (Sphere.A D) m V (2*Sphere.depth D) (Nat.clog 2 ℓ) (radix D) (LiftedSearch.width D) ℓ)
      t (Nat.clog 2 ℓ)) (Nat.clog 2 ℓ)) (by
        unfold Damping.weightBits
        conv_rhs => lhs; rw [← Fintype.card_fin (2*Sphere.depth D+2),← card_univ]
        conv_rhs => rw [← smul_eq_mul]
        apply sum_le_card_nsmul
        intro i _
        apply Nat.add_le_add_right
        apply Nat.clog_mono_right
        rw [Damping.frequency_count]
        exact ((z i).width_le _).trans (single_le_prod (f:=fun j => (z j).period (2*Sphere.depth D+2))
          (fun i _ => (z i).positive.trans_le ((z i).width_le _)) (mem_univ i)))
  have hM := (((hp.plus (P 4) hn).plus hf hn).plus (hbits.plus hweight hn) hn)
  exact (((hM.plus hbits hn).plus (hdc.plus (P 1) hn) hn).plus (P 32) hn)

theorem fits (u : ℕ) : ∃ r s k, ∀ (D : CurveInput) {m J ℓ lo hi : ℕ} (l : Level (Sphere.A D) m)
    (w : Word (input D).B (input D).d) (j : Edge.Step w),
    2 < bitSpan D.q → m ≤ 7*(input D).d → J ≤ Sphere.radius (radix D) (LiftedSearch.width D) →
    ℓ ≤ overhead u (bitSpan D.q) → hi-lo ≤ 2^bitSpan D.q →
    ∀ h : lo < hi, Fits D w j l J r s k ℓ h := by
  obtain ⟨p,hp⟩ := precision_bound u
  obtain ⟨t,ht⟩ := actual_width
  refine ⟨windowR p (t+1),1+(windowC p (t+1)+1),windowK p (t+1),?_⟩
  intro D m J ℓ lo hi l w j hn hm hJ hℓ hlen h
  let n := bitSpan D.q
  let x := request D w j l J ℓ h
  have hl : 2 ≤ Nat.clog 2 n := by
    by_contra! ha
    have hu := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 n ≤ 1 by omega))
    have hh : 2 < n := hn
    omega
  apply schedule_bounds (w:=x.1) (M:=x.2.1) (t:=x.2.2) (bitSpan_gt_one _) hl
    (Edge.counts j.isLt).2.1 (hp D l w j hm hJ hℓ)
  · change PolyAt n (t+1) (Nat.clog 2 (hi-lo))
    exact (Nat.clog_le_of_le_pow hlen).trans (Nat.le_self_pow (by omega) _)
  · intro i
    simp only [x,request,prepend,Fin.cons_succ]
    exact (ht D w j hn hm i).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (show 0 < Nat.clog 2 n by omega) (Nat.le_succ t)))

end ECSolve.FineDigits.SphereGrid
