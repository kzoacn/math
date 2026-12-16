import ECSolve.PaperSphereWeightSource
namespace ECSolve.FineDigits.SphereGrid
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset ShortBox Lifted
open Signed.Compress Newton.Formula PaperRate TraceCRT.BinaryPT Primary ECIdentity Digits
open PaperRate.LiftedSearch Teich
variable {a m g n ℓ k H B u : ℕ}

open Window Signed

theorem source_height (p : ℕ) : ∃ k, ∀ (D : CurveInput)
    (w : Word (input D).B (input D).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth D)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level (Sphere.A D) m) (σ : Fin (Edge.quotientCount w j.val) → Bool)
    (c : Coset m (2*Sphere.depth D)) {ℓ J : ℕ} [Fact ℓ.Prime]
    (b : SlotsFor (LiftedSearch.width D) m (Sphere.depth D) → ZMod ℓ),
    J ≤ Sphere.radius (radix D) (LiftedSearch.width D) →
    ℓ ≤ overhead p (bitSpan D.q) →
    let n := bitSpan D.q
    let a := LiftedSearch.width D
    let A := Sphere.A D
    let M := Sphere.truncation D
    let V := Signed.radius A m (Sphere.top D)
    let g := Sphere.depth D
    let z := scales (Grid.reduced l ℓ) V J (2*g)
    let s := gridPrecision A m V J (radix D) a (2*g) ℓ
    let F := Signed.Compress.forms w j r L σ c a A M
    let Q := Signed.Compress.phase (Signed.Compress.limit (Sphere.size D) A m (Sphere.top D))
      (RAM.addresses a (Newton.Formula.axes a m (2*g))) b
    let R := SphereGrid.rows a (radix D) c
    let H := overhead k n
    (∀ i, (augmentRow (radix D) F i).Height H) ∧
      (rowSquares z R s).Height H ∧
      ∀ h < ℓ-1, ∀ i : Damping.Frequency z,
        ((Q.scale ((h:ℚ)/(ℓ-1:ℕ))).add (rowPhase z R i)).Height H := by
  obtain ⟨v,hv⟩ := gridInputs p
  obtain ⟨k,hk⟩ := low_source (z:=fun _ n => overhead v n) ⟨v,fun _ _ _ => le_rfl⟩
  refine ⟨k,?_⟩
  intro D w j r m L l σ c ℓ J _ b hJ hℓ n a A M V g z s F Q R H
  have hm' : m ≤ 7*(input D).d := by
    have := Signed.dimension r L
    have := (Edge.counts j.isLt).1
    have := (Edge.counts j.isLt).2.1
    omega
  let u := overhead v n
  have hu : formBound u + squareBound u + quadBound u ≤ H := hk 0 n (bitSpan_gt_one _)
  obtain ⟨ha,hm,hg,hq,hS,hV,hc,hA,hY,hM,hs⟩ := hv D l w j hm' hJ hℓ
  have hr : Sphere.radius (radix D) a ≤ u := (show Sphere.radius (radix D) a ≤ Sphere.size D
    by unfold Sphere.size Sphere.alphabet a; omega).trans hS
  have hB : radix D ≤ u := (Sphere.large (width_pos D)).trans hS
  have hh : ∀ i, (augmentRow (radix D) F i).Height (formBound u) := by
    intro i
    unfold formBound
    cases i using Fin.cases
    · rw [augmentRow,Fin.cons_zero]
      refine (index_height _ _ (hr.trans Nat.lt_two_pow_self.le)
        (hB.trans Nat.lt_two_pow_self.le)).mono (le_trans ?_ (Nat.le_add_right ..))
      have ha' : a ≤ u := ha
      gcongr
    · rw [augmentRow,Fin.cons_succ]
      refine (forms_height w j r L σ c hA hM (input D).hb hY _).mono
        (le_trans ?_ (Nat.le_add_left ..))
      unfold testHeight outputHeight
      change Sphere.depth D ≤ u at hg
      gcongr
  have hsq : (rowSquares z R s).Height (squareBound u) :=
    square_height _ c hs hJ hr hV hc
  refine ⟨fun i => (hh i).mono (by omega),⟨fun i => (hsq.weight i).mono (by omega),
    fun i => (hsq.form i).mono (by omega)⟩,?_⟩
  intro h hlt i
  have hl : Signed.Compress.limit (Sphere.size D) A m (Sphere.top D) ≤ u :=
    max_le hS (max_le ((Nat.sqrt_le_self _).trans hc) ((Nat.sqrt_le_self _).trans hV))
  have hp : Q.Height (phaseBound u) := by
    refine (phase_height _ _ _).mono ?_
    unfold phaseBound RAM.dimCount Expand.edgeTags Newton.Formula.axes
    have ha' : a ≤ u := ha
    have hm'' : m ≤ u := hm
    have hg' : g ≤ u := hg
    have hq' : ℓ ≤ u := hq
    gcongr
  have ht : ℓ-1 ≤ u := (Nat.sub_le ..).trans hq
  have hf := LLL.rb_div (LLL.rb_nat ((hlt.le.trans ht).trans Nat.lt_two_pow_self.le))
    (LLL.rb_nat (ht.trans Nat.lt_two_pow_self.le))
  exact ((hp.scale hf).add (rowPhase_height _ c ha hm hg hJ hr hV hc i)).mono
    (show quadBound u ≤ H by omega)

end ECSolve.FineDigits.SphereGrid
