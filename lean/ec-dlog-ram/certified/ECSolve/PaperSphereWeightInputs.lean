import ECSolve.PaperSphereWeightForms
import ECSolve.PaperSphereCallsCRT
namespace ECSolve.FineDigits.SphereGrid
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset ShortBox Lifted
open Signed.Compress Newton.Formula PaperRate TraceCRT.BinaryPT Primary ECIdentity Digits
open PaperRate.LiftedSearch Teich
variable {a m g n ℓ k H B u : ℕ}


def gridPrecision (A m V J B a g ℓ : ℕ) :=
  Damping.precision (g+2) (targetBits A m V g (Nat.clog 2 ℓ) B a ℓ)
    (bits A m V J g a) (Nat.clog 2 ℓ)

theorem gridInputs (p : ℕ) : ∃ k, ∀ (D : CurveInput) {m J ℓ : ℕ}
    (_l : Level (Sphere.A D) m) (w : Word (input D).B (input D).d) (_j : Edge.Step w),
    m ≤ 7*(input D).d → J ≤ Sphere.radius (radix D) (LiftedSearch.width D) →
    ℓ ≤ overhead p (bitSpan D.q) →
    let n := bitSpan D.q
    let a := LiftedSearch.width D
    let A := Sphere.A D
    let V := Signed.radius A m (Sphere.top D)
    let g := Sphere.depth D
    let u := overhead k n
    a ≤ u ∧ m ≤ u ∧ g ≤ u ∧ ℓ ≤ u ∧ Sphere.size D ≤ u ∧ V ≤ u ∧ ShortBox.cutoff A m ≤ u ∧
    A^2+1 ≤ 2^u ∧ (input D).B ≤ 2^u ∧ Sphere.truncation D ≤ 2^u ∧
    gridPrecision A m V J (radix D) a (2*g) ℓ ≤ u := by
  obtain ⟨b,hb⟩ := Sphere.limits
  obtain ⟨c,hc⟩ := sizes b
  obtain ⟨t,ht⟩ := precision_bound p
  have hn' : Low (fun _ n => ceilSqrt n) :=
    ⟨1,fun _ _ _ => by rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hn'.pow 2).mono fun _ _ _ => le_ceilSqrt_sq _
  have ho (i) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  have hc' := ((ho b).pow 2).add (Low.const 1)
  have hg := (hn.pow (7*20+(5+1)))
  have hm' := (hn.pow ((b*20+(7*20+7*20))+(5+1)))
  have hs := ((hn.pow t).add ((((Low.const 2).mul (ho b)).add (Low.const 2)).mul (ho p))).add
    (Low.const 12)
  obtain ⟨k,hk⟩ := (((((((ho b).add (ho c)).add (ho p)).add hc').add hg).add hm').add hs)
  refine ⟨k,?_⟩
  intro D m J ℓ l w j hm hJ hℓ n a A V g u
  have hq : 1 < n := bitSpan_gt_one _
  obtain ⟨hS,ha,hA,hD,hg',hT,hM,_⟩ := hb D
  have hv := hc hq hA (hm.trans hD) hT
  have hY := RangeAt.grouped D
  have hy := hY.mono (Admissible.grouped_bounds (selector D.presentation.p) _).1
  have hM' := ((RangeAt.small hq (le_refl (overhead b n))).times (hy.times hy)).mono
    (y:=Sphere.truncation D) (by simpa only [sq,Sphere.Y] using hM)
  have hh : overhead b n + overhead c n + overhead p n + (overhead b n ^2+1) +
      n^(7*20+(5+1)) + n^((b*20+(7*20+7*20))+(5+1)) +
      (n^t + (2*overhead b n+2)*overhead p n + 12) ≤ u := hk 0 n hq
  have hP := ht D l w j hm hJ hℓ
  have hlog := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=ℓ)).le).trans hℓ
  have hp := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hg') 2) hlog
  unfold PolyAt precisionBits Damping.aggregateBits at hP
  have hA' := Nat.add_le_add_right (Nat.pow_le_pow_left hA 2) 1
  have hB := hY.logarithm hq
  have hM'' := hM'.logarithm hq
  unfold PolyAt at hB hM''
  dsimp only [n,u] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold a; omega
  · omega
  · unfold g; omega
  · omega
  · omega
  · unfold V A; omega
  · unfold A; omega
  · exact (show A^2+1 ≤ u by unfold A u n; omega).trans Nat.lt_two_pow_self.le
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
  · unfold gridPrecision Damping.precision V A g a
    omega

end ECSolve.FineDigits.SphereGrid
