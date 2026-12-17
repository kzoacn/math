import ECSolve.CountDense
import ECSolve.PrimaryInput

/-!
# Curve coefficients and the width of the two-row state

The prime and the finite field vary with the input. Boundedness of the
four coefficient lists follows from the exact degree theorem and trimming
at every iteration.
-/

namespace ECSolve.Count.Recurrence

open WeierstrassCurve ECSolve.TraceCRT.BinaryPT Normalize.Bits

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {W : ∀ i, Affine (K i)} {ℓ : I → ℕ}

theorem pt_two (hk : PField X K) : P X (fun i => (2 : K i)) :=
  (hk.natCast (P.const X 2)).congr fun _ => Nat.cast_ofNat

theorem pt_four (hk : PField X K) : P X (fun i => (4 : K i)) :=
  (hk.natCast (P.const X 4)).congr fun _ => Nat.cast_ofNat

theorem pt_b₂ (hk : PField X K) (hw : P X W) : P X (fun i => (W i).b₂) := by
  have h := coefficients hw
  exact hk.add (hk.pow h.fst (P.const X 2)) (hk.mul (pt_four hk) h.snd.fst)

theorem pt_b₄ (hk : PField X K) (hw : P X W) : P X (fun i => (W i).b₄) := by
  have h := coefficients hw
  exact hk.add (hk.mul (pt_two hk) h.snd.snd.snd.fst) (hk.mul h.fst h.snd.snd.fst)

theorem pt_b₆ (hk : PField X K) (hw : P X W) : P X (fun i => (W i).b₆) := by
  have h := coefficients hw
  exact hk.add (hk.pow h.snd.snd.fst (P.const X 2)) (hk.mul (pt_four hk) h.snd.snd.snd.snd)

theorem pt_b₈ (hk : PField X K) (hw : P X W) : P X (fun i => (W i).b₈) := by
  have h := coefficients hw
  have u := hk.mul (hk.pow h.fst (P.const X 2)) h.snd.snd.snd.snd
  have v := hk.mul (hk.mul (pt_four hk) h.snd.fst) h.snd.snd.snd.snd
  have w := hk.mul (hk.mul h.fst h.snd.snd.fst) h.snd.snd.snd.fst
  have z := hk.mul h.snd.fst (hk.pow h.snd.snd.fst (P.const X 2))
  exact hk.sub (hk.add (hk.sub (hk.add u v) w) z) (hk.pow h.snd.snd.snd.fst (P.const X 2))

theorem start_pt (hk : PField X K) : P X (fun i => (start : State (K i))) :=
  (hk.one.singleton.pair (P.nil (A := K))).pair
    ((hk.zero.cons hk.one.singleton).pair hk.one.singleton)

variable [∀ i, DecidableEq (K i)]

theorem width_loop (hk : PField X K) (hΔ : ∀ i, (W i).Δ ≠ 0) (hs : Small X ℓ) :
    ∃ k : ℕ, ∀ i j, j ≤ ℓ i →
      (encode (loop (W i) j).val).width ≤ ((X i).width+2)^k := by
  have hl := hk.bounded.list ((hs.succ.pow 2).succ)
  have hr := hl.prod hl
  obtain ⟨k,hw⟩ := hr.prod hr
  refine ⟨k,fun i j hj => ?_⟩
  obtain ⟨⟨hu,hv⟩,⟨hw₁,hw₂⟩⟩ := short_loop (hΔ i) j
  have ha : j^2+1 ≤ (ℓ i+1)^2+1 := by gcongr; omega
  have hb : (j+1)^2+1 ≤ (ℓ i+1)^2+1 := by gcongr
  exact hw i ((⟨_,hu.trans ha⟩,⟨_,hv.trans ha⟩),(⟨_,hw₁.trans hb⟩,⟨_,hw₂.trans hb⟩))

end ECSolve.Count.Recurrence
