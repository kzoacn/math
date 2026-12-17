import ECSolve.PaperSphereCRTWork
namespace ECSolve.FineDigits.SphereCRT
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {A g m Y d a : ℕ}

def ceiling (u : ℕ) :=
  prepare (inputSize u u u u u u u u (RAM.liftBits (2*u) (2*u) (2*u)) u u) + arithmetic u u

theorem low_ceiling {u : ℕ → ℕ → ℕ} (h : Low u) : Low (fun p n => ceiling (u p n)) := by
  have x := h.add (Low.const 1)
  have h₈ := ((((((h.add h).add h).add h).add h).add h).add h).add h
  have hs := (((h₈.add (RAM.low_bits ((Low.const 2).mul h))).add h).add h).add (low_cutoff h h)
  have hp := (Low.const 1024).mul ((hs.add (Low.const 1)).pow 5)
  have h₃ := x.pow 3
  exact hp.add (x.mul ((((Low.const 128).mul h₃).add
    ((Low.const 256).mul h₃)).add (Low.const 8)))

theorem work_bound (B : Presentation) (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    {R D h u : ℕ} (hf : Fits B w j r L A R a D h)
    (hu : h ≤ u) (hn : Sphere.alphabet R a ≤ u) (ha : a ≤ u) (hA : A ≤ u) (hm : m ≤ u)
    (hD : D ≤ u) (hg : g ≤ u) (hr : B.degree ≤ u) (hp : B.p.log2 ≤ u) :
    work B w j r L A R a D ≤ ceiling u := by
  have hb := (RAM.mass_bits (A:=A) (g:=2*g) (levels L r)).trans
    (RAM.liftBits_mono (u:=2*u) (by omega) (by omega) (Nat.mul_le_mul_left 2 hg))
  have he := hf.exponent.trans hu
  have ht := hf.precisionBits.trans hu
  have hd := hf.degree.trans hu
  have hz := hf.scan.trans hu
  unfold auxDegree at hd hz
  unfold crtBits at ht hz
  have hc : cutoff A m ≤ cutoff u u := by unfold cutoff; gcongr
  unfold work nodeWork ceiling
  dsimp only
  refine Nat.add_le_add ?_ ?_
  · unfold prepare inputSize
    gcongr
  · unfold arithmetic scanWork coeffWork
    gcongr

theorem work_uniform : ∃ k, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m),
    work (oddInput T).presentation w j r L (Sphere.A T) (radix T) (width T) (Sphere.top T) ≤
      overhead k (bitSpan T.q) := by
  obtain ⟨c,hc⟩ := Sphere.limits
  obtain ⟨b,hb⟩ := fits
  have h₀ : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have h₁ : Low (fun _ n => n) := (h₀.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have h₂ : Low (fun _ n => overhead c n) := ⟨c,fun _ _ _ => le_rfl⟩
  have h₃ : Low (fun _ n => overhead b n) := ⟨b,fun _ _ _ => le_rfl⟩
  obtain ⟨k,hk⟩ := low_ceiling ((h₁.add h₂).add h₃)
  refine ⟨k,?_⟩
  intro T w j r m L
  have hm := Signed.dimension r L
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  have hm' : m ≤ 7*(input T).d := by omega
  obtain ⟨hn,hw,hA,hD,hg,ht,_⟩ := hc T
  obtain ⟨hr,hp⟩ := RAM.input_size T
  unfold Sphere.size at hn
  refine le_trans (work_bound _ _ _ _ _ (hb T w j r L) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (hk 0 _ (bitSpan_gt_one T.q))
  all_goals omega

/-- The outer node loop contributes the separate Y² factor. -/
theorem total_work : ∃ k, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m),
    let s := work (oddInput T).presentation w j r L (Sphere.A T) (radix T) (width T) (Sphere.top T)
    (Sphere.degree T+1) * s ≤
      overhead k (bitSpan T.q) * Sphere.Y (bitSpan T.q)^2 := by
  obtain ⟨a,ha⟩ := work_uniform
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
  refine (Nat.mul_le_mul hd (ha T w j r L)).trans_eq ?_
  unfold overhead
  rw [pow_add]
  exact mul_right_comm _ _ _


end ECSolve.FineDigits.SphereCRT
