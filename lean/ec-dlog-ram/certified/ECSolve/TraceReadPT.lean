import ECSolve.TraceReadPointPT
import ECSolve.TraceReadCost

/-!
# Bit complexity of reading a residue

A single uniform binary program handles all input fields with a supplied
`PField` certificate, all curves, and all coefficient lists. The bound
on the prime is a bound on its numerical value. There is no such
assumption on the field size.
-/

namespace ECSolve.TraceRead

open TraceCRT.BinaryPT

theorem Surface.scan_le {K : Type*} [Field K] [DecidableEq K] (S : Surface K) (q ℓ k : ℕ) :
    (S.scan q ℓ k).val ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [Surface.scan]
    split <;> omega

namespace Ready

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  [∀ i, DecidableEq (K i)] {S : ∀ i, Surface (K i)} (R : Ready X S) {q ℓ m : I → ℕ}

include R

theorem check (hq : P X q) (hl : P X ℓ) (hs : Small X ℓ) (hm : P X m)
    (hp : ∀ i, 0 < ℓ i) : P X (fun i => ((S i).check (q i) (ℓ i) (m i)).val) := by
  have hq' := hq.nmod hl
  have hqs : Small X (fun i => q i % ℓ i) := hs.mono fun i => (Nat.mod_lt _ (hp i)).le
  have ht : P X (fun i => traceDigit (q i) (ℓ i) (m i)) :=
    ((hq'.succ.nadd hl).nsub hm).nmod hl
  have hts : Small X (fun i => traceDigit (q i) (ℓ i) (m i)) :=
    hs.mono fun i => (Nat.mod_lt _ (hp i)).le
  have hA := R.pointSecond hq
  have hB := R.times R.pointStart hq' hqs
  have hC := R.times (R.pointFirst hq) ht hts
  apply ((ht.eq (P.const X 0)).ite (R.checksInverse hA hB) (R.checksSum hA hB hC)).congr
  intro i
  simp only [Surface.check]
  split <;> rfl

theorem scan (hq : P X q) (hl : P X ℓ) (hs : Small X ℓ) (hp : ∀ i, 0 < ℓ i) :
    P X (fun i => ((S i).scan (q i) (ℓ i) (ℓ i)).val) := by
  obtain ⟨k,hk⟩ := Bounded.fin hl.succ
  refine hl.loop hs (A := fun _ _ => ℕ)
    (fun i j => ((S i).scan (q i) (ℓ i) j).val) ?_ (P.const X 0) ?_
  · exact ⟨k,fun i j hj => hk i ⟨_,Nat.lt_succ_of_le (((S i).scan_le _ _ j).trans hj)⟩⟩
  intro J Y σ h j _ hj hu
  have ht := (R.pull h).check (hq.pull h) (hl.pull h) (hs.pull h) hj (fun t => hp (σ t))
  exact ht.bite hj hu

end Ready
end ECSolve.TraceRead

namespace ECSolve.TraceCRT.BinaryPT.PField

open TraceRead WeierstrassCurve

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  [∀ i, DecidableEq (K i)] {W : ∀ i, Affine (K i)} {g : ∀ i, List (K i)} {q ℓ : I → ℕ}

theorem traceResidue (hk : PField X K) (hw : P X W) (hq : P X q) (hl : P X ℓ)
    (hs : Small X ℓ) (hg : P X g) (hp : ∀ i, 0 < ℓ i) :
    P X (fun i => (readResidue (W i) (q i) (ℓ i) (g i)).val) := by
  apply (hk.traceLead hg).optionCases
  · intro J Y σ _ hz
    exact (P.const Y 0).congr fun j => by simp only [readResidue,dif_pos (hz j)]
  intro J Y σ h a ha _
  have hn (j : J) : (Dense.lead (g (σ j))).val ≠ none := by rw [ha j]; simp
  let S : ∀ j, Surface (K (σ j)) := fun j =>
    ⟨W (σ j),g (σ j),mt (Dense.lead_none _).mpr (hn j)⟩
  have R : Ready Y S := ⟨hk.pull h,hw.pull h,hg.pull h⟩
  apply (R.scan (hq.pull h) (hl.pull h) (hs.pull h) (fun j => hp (σ j))).congr
  intro j
  simp only [readResidue,dif_neg (hn j)]
  rfl

theorem traceResidueTotal (hk : PField X K) (hw : P X W) (hq : P X q) (hl : P X ℓ)
    (hs : Small X ℓ) (hg : P X g) :
    P X (fun i => (readResidue (W i) (q i) (ℓ i) (g i)).val) := by
  apply (hl.eq (P.const X 0)).boolCases
  · intro J Y σ _ h
    apply (P.const Y 0).congr
    intro j
    have hz := of_decide_eq_true (h j)
    rw [hz]
    simp only [readResidue]
    split <;> rfl
  intro J Y σ h hn
  exact (hk.pull h).traceResidue (hw.pull h) (hq.pull h) (hl.pull h) (hs.pull h)
    (hg.pull h) (fun j => Nat.pos_of_ne_zero (of_decide_eq_false (hn j)))

end ECSolve.TraceCRT.BinaryPT.PField
