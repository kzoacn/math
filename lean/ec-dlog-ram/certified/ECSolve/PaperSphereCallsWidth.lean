import ECSolve.PaperSphereCallsSchedule
namespace ECSolve.FineDigits.SphereGrid
open PaperRate TraceCRT.BinaryPT PaperRate.LiftedSearch Primary ShortBox Lifted
open ECIdentity Digits Signed.Compress
variable {n x y i j : ℕ}

theorem sqrt_dim {n : ℕ} (hn : 1 < n) :
    ceilSqrt n * ceilQuot (ceilSqrt n) (dimension n) ≤
      20 * (dimension n * Nat.clog 2 n) := by
  let L := Nat.clog 2 n
  have hl : 0 < L := Nat.clog_pos (by decide) hn
  have hx : 12*n ≤ dimension n ^ 2 * L := by
    unfold dimension SizeRate.tunedDim
    rw [one_mul]
    refine le_trans ?_ (Nat.mul_le_mul_right L (le_ceilSqrt_sq _))
    have := Nat.mod_add_div (12*n+L-1) L
    have hu := Nat.mod_lt (12*n+L-1) hl
    change 12*n ≤ ceilQuot (12*n) L * L
    rw [mul_comm _ L,ceilQuot]
    omega
  have ht : ceilSqrt n ^ 2 ≤ 4*n := by
    have hs := Nat.sqrt_le n
    have he := ceilSqrt_le_succ n
    nlinarith [Nat.sqrt_le_self n]
  have hp : 0 < dimension n := SizeRate.tunedDim_pos (by decide) (by decide) hn
  apply Nat.le_of_mul_le_mul_right _ hp
  have hg := Nat.mul_le_mul_left (ceilSqrt n) (places_bound hn)
  unfold places at hg
  change _ ≤ 20*(dimension n*L)*dimension n
  nlinarith only [ht,hx,hg,Nat.zero_le n]

def RangeAt (n i x : ℕ) := x ≤ 2^(i*(dimension n * Nat.clog 2 n))

namespace RangeAt
theorem mono (h : RangeAt n i x) (h' : y ≤ x) : RangeAt n i y := le_trans h' h
theorem times (h : RangeAt n i x) (h' : RangeAt n j y) : RangeAt n (i+j) (x*y) := by
  unfold RangeAt at *
  rw [add_mul,pow_add]
  exact Nat.mul_le_mul h h'
theorem plus (h : RangeAt n i x) (hn : 1 < n) (h' : RangeAt n j y) :
    RangeAt n (i+j+1) (x+y) := by
  have hp : 0 < dimension n := SizeRate.tunedDim_pos (by decide) (by decide) hn
  have hl := Nat.clog_pos (by decide : 1 < 2) hn
  unfold RangeAt at *
  rw [add_mul,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (by positivity)))
  rw [show (1:ℕ).succ = 2 by decide,mul_two,add_mul]
  exact Nat.add_le_add (h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    (h'.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

theorem small (hn : 1 < n) (h : x ≤ overhead i n) : RangeAt n (i*20) x := by
  unfold overhead at h
  refine le_trans h ?_
  rw [← pow_mul]
  have hd : 0 < dimension n := SizeRate.tunedDim_pos (by decide) (by decide) hn
  have hs : 0 < ceilQuot (ceilSqrt n) (dimension n) := by
    unfold ceilQuot
    exact Nat.div_pos (by have := small_pos hn; omega) hd
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right i ((Nat.le_mul_of_pos_right _ hs).trans (sqrt_dim hn))]

theorem const (hn : 1 < n) (x : ℕ) : RangeAt n (x*20) x :=
  small hn (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.one_lt_two_pow (small_pos hn).ne') _))

theorem grouped (D : CurveInput) : RangeAt (bitSpan D.q) (7*20) (input D).B := by
  let n := bitSpan D.q
  have hn : 1 < n := bitSpan_gt_one _
  refine le_trans (Nat.pow_le_pow_left (radix_bound (selector D.presentation.p) hn)
    (ceilQuot (ceilSqrt n) (dimension n))) ?_
  unfold overhead
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  dsimp only [n] at *
  nlinarith only [sqrt_dim hn]

end RangeAt

private def capped (k : ℕ) (f : ℕ × ℕ × ℕ → ℕ) (p n : ℕ) :=
  min (f ((Encodable.decode p).getD default)) (overhead k n)
private theorem capped_low (k : ℕ) (f : ℕ × ℕ × ℕ → ℕ) : Low (capped k f) :=
  ⟨k,fun _ _ _ => min_le_right _ _⟩

theorem sizes (k : ℕ) : ∃ c, ∀ {A m D n : ℕ}, 1 < n →
    A ≤ overhead k n → m ≤ overhead k n → D ≤ overhead k n →
    Signed.radius A m D + carry A (cutoff A m) + (cutoff A m+1) ≤ overhead c n := by
  have ha := capped_low k (·.1)
  have hm := capped_low k (·.2.1)
  have ht := capped_low k (·.2.2)
  have hh := (((Low.const 4).mul hm).mul (((ha.pow 2).add (Low.const 1)).pow 2)).mono
    (g:=fun p n => cutoff (capped k (·.1) p n) (capped k (·.2.1) p n))
    (fun _ _ _ => Nat.div_le_self _ _)
  obtain ⟨c,hc⟩ := ((low_radius ha hm ht).add (low_carry ha hm)).add (hh.add (Low.const 1))
  refine ⟨c,?_⟩
  intro A m D n hn hA hM hD
  simpa only [capped,Encodable.encodek,Option.getD_some,min_eq_left hA,min_eq_left hM,
    min_eq_left hD] using hc (Encodable.encode (A,m,D)) n hn

theorem actual_width : ∃ r, ∀ (D : CurveInput) {m : ℕ}
    (w : Word (input D).B (input D).d) (j : Edge.Step w), 2 < bitSpan D.q → m ≤ 7*(input D).d →
    let n := bitSpan D.q
    ∀ i, Nat.clog 2 (Signed.Compress.windows (g:=Sphere.depth D) (m:=m) w j
      (Sphere.A D) (Sphere.truncation D) (Sphere.top D) i).len ≤
      dimension n * (Nat.clog 2 n)^r := by
  obtain ⟨k,hk⟩ := Sphere.limits
  obtain ⟨c,hc⟩ := sizes k
  suffices h : ∃ b, ∀ (D : CurveInput) {m : ℕ}, m ≤ 7*(input D).d →
      RangeAt (bitSpan D.q) b (testWidth (Sphere.A D^2+1) (Sphere.truncation D)
        (input D).B (Sphere.depth D) (Signed.Compress.span (Sphere.A D) m
          (Sphere.depth D) (Sphere.top D))+1) by
    obtain ⟨b,hb⟩ := h
    refine ⟨b+1,?_⟩
    intro D m w j hn hm n i
    have hx := (filtered_count (A:=Sphere.A D) (m:=m) (g:=Sphere.depth D) w j (input D).hb
      (Sphere.truncation D) (Sphere.top D)).2 i
    have hl : 2 ≤ Nat.clog 2 n := by
      have ht := Nat.le_pow_clog (by decide : 1 < 2) n
      by_contra! h
      have hu := ht.trans (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 n ≤ 1 by omega))
      have hh : 2 < n := hn
      omega
    apply Nat.clog_le_of_le_pow
    refine (le_trans hx (hb D hm)).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_succ]
    change b*(dimension n * Nat.clog 2 n) ≤ _
    have hu : b ≤ Nat.clog 2 n ^ b := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hl _)
    exact le_trans (Nat.mul_le_mul_right _ hu) (by rw [mul_left_comm])
  refine ⟨?_,?_⟩
  swap
  intro D m hm
  have hn := bitSpan_gt_one D.q
  obtain ⟨_,_,ha,hm',_,ht,hM,hY⟩ := hk D
  have hv := hc hn ha (hm.trans hm') ht
  have hz := RangeAt.small hn ((Nat.add_le_add_right
    (Nat.sqrt_le_self (Signed.radius (Sphere.A D) m (Sphere.top D))) _).trans
    ((Nat.le_add_right _ _).trans hv))
  have hy := (RangeAt.grouped D).mono (Admissible.grouped_bounds (selector D.presentation.p) _).1
  have ho := RangeAt.small hn (le_refl (overhead k _))
  have h1 := RangeAt.const hn 1
  have h2 := RangeAt.const hn 2
  have hu := (ho.times hy).mono hY
  have hp := (hu.times hu).mono (x:=_) (show (Sphere.A D^2+1)^(2*Sphere.depth D) ≤ _ by
    rw [mul_comm 2,pow_mul,sq])
  have hH := hp.times hz
  have hM' := (ho.times (hy.times hy)).mono (by simpa only [sq,Sphere.Y] using hM)
  have h3 := h2.times hH
  have h4 := (RangeAt.grouped D).times (hH.plus hn h1)
  have h5 := ((RangeAt.const hn 8).times hM').times hH
  have h6 := hp.times (h3.plus hn h1)
  exact ((((h3.plus hn h4).plus hn (h5.plus hn h6)).plus hn (hH.plus hn h1)).plus hn h1)
end ECSolve.FineDigits.SphereGrid
