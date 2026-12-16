import ECSolve.PrimaryComponent
import ECSolve.PrimaryPowerProgram
import ECSolve.PrimaryInput
import ECSolve.NormalizeBits

/-!
# Binary programs for the characteristic-p component

A loop over the input bits of p simulates the Miller ladder with one
bounded register. The same arithmetic programs work in varying finite
fields and at every reachable digit-lifting state.
-/

namespace ECSolve.Primary

open ECSolve.TraceCRT.BinaryPT WeierstrassCurve Affine Normalize

theorem chord_eq {L : Type*} [Field L] [DecidableEq L] {V : Affine L} (A B : V.Point) :
    chord A B =
      if A = 0 then 0 else if B = 0 then 0
      else if xCoord A = xCoord B ∧ yCoord A = V.negY (xCoord B) (yCoord B) then 0
      else -(V.slope (xCoord A) (xCoord B) (yCoord A) (yCoord B) + V.a₁ / 2) := by
  cases A with
  | zero => cases B <;> rfl
  | some x y h =>
    rw [if_neg (Point.some_ne_zero h)]
    cases B with
    | zero => rfl
    | some u v k => rw [if_neg (Point.some_ne_zero k)]; rfl

namespace Program

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)]
  [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)] {W : ∀ i, Affine (K i)}
  {A B : ∀ i, (W i).Point} {r s : ∀ i, Register (W i)}
  {p a : I → ℕ} {read : ∀ i, K i → ℕ}

theorem group (hf : PField X K) (hW : P X W) : GroupProgram X (fun i => (W i).Point) where
  bounded := Bits.point_bounded W hf.bounded
  faithful := by
    have := hf.faithful
    intro i
    infer_instance
  zero := Bits.point_zero X W
  addFn := Bits.point_addFn hf hW
  negFn := Bits.point_negFn hf hW

theorem chord (hf : PField X K) (hW : P X W) (hA : P X A) (hB : P X B) :
    P X (fun i => Primary.chord (A i) (B i)) := by
  have hx := Bits.readX hf hA
  have hy := Bits.readY hf hA
  have hu := Bits.readX hf hB
  have hv := Bits.readY hf hB
  have hs := Bits.slope hf hW hx hu hy hv
  have h2 : P X (fun i => (2:K i)) :=
    (hf.natCast (P.const X 2)).congr fun _ => by simp
  have ht : P X (fun i => decide (xCoord (A i) = xCoord (B i) ∧
      yCoord (A i) = (W i).negY (xCoord (B i)) (yCoord (B i)))) :=
    ((hf.eq hx hu).band (hf.eq hy (Bits.negY hf hW hu hv))).congr fun _ => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
  have hval := hf.neg (hf.add hs (hf.div (Bits.coefficients hW).fst h2))
  exact ((Bits.is_zero hf hA).ite hf.zero ((Bits.is_zero hf hB).ite hf.zero
    (ht.ite hf.zero hval))).congr fun _ => (chord_eq ..).symm

theorem combine (hf : PField X K) (hW : P X W) (hr : P X r) (hs : P X s) :
    P X (fun i => Primary.combine (r i) (s i)) :=
  (Bits.point_add hf hW hr.fst hs.fst).pair
    (hf.add (hf.add hr.snd hs.snd) (chord hf hW hr.fst hs.fst))

theorem miller (hf : PField X K) (hW : P X W) (hp : P X p) (hA : P X A) :
    P X (fun i => ladder (A i) (p i).size (p i)) := by
  let st := fun i (j : ℕ) => ladder (A i) j (p i >>> ((p i).size-j))
  have hb := (Bits.point_bounded W hf.bounded).prod hf.bounded
  obtain ⟨k,hk⟩ := hb
  refine (hp.size.loop (A := fun i _ => Register (W i)) hp.bitSize st
    ⟨k,fun i _ _ => hk i _⟩ ((Bits.point_zero X W).pair hf.zero) ?_).congr ?_
  · intro J Y σ sub j hj hjp hu
    have hf' := hf.pull sub
    have hW' := hW.pull sub
    have hn := (hp.pull sub).shiftRight ((hp.size.pull sub).nsub hjp.succ)
    have he := (hn.nmod (P.const Y 2)).eq (P.const Y 0)
    have hz := (Bits.point_zero X W).pair hf.zero
    have hv := he.ite (hz.pull sub) ((hA.pair hf.zero).pull sub)
    apply (combine hf' hW' (combine hf' hW' hu hu) hv).congr
    intro t
    have h : (p (σ t)).size - j t = (p (σ t)).size - (j t+1) + 1 := by
      have := hj t
      omega
    unfold st
    rw [h,Nat.shiftRight_succ,ladder]
  intro i
  unfold st
  rw [Nat.sub_self,Nat.shiftRight_zero]

theorem coordinate (hf : PField X K) (hW : P X W) (hp : P X p) (hA : P X A) :
    P X (fun i => Primary.coordinate (p i) (A i)) :=
  (miller hf hW hp hA).snd

theorem guess (hf : PField X K) (hW : P X W) (hp : P X p) (hr : PF X read) :
    PF₂ X (fun i => digit (W := W i) (p i) (read i)) := by
  intro J Y σ sub A B hA hB
  have hf' := hf.pull sub
  have hW' := hW.pull sub
  have hp' := hp.pull sub
  have hc := hr sub (hf'.div (coordinate hf' hW' hp' hB) (coordinate hf' hW' hp' hA))
  exact (hp'.eq (P.const Y 2)).ite ((group hf hW).parity sub hA hB) hc

theorem solve (hf : PField X K) (hW : P X W) (hp : P X p) (hpos : ∀ i, 0 < p i)
    (hr : PF X read) (ha : P X a) (hs : Small X a) (hA : P X A) (hB : P X B) :
    P X (fun i => Primary.solve (p i) (a i) (read i) (A i) (B i)) :=
  (group hf hW).power hp hpos ha hs hA hB (guess hf hW hp hr)

end Program

namespace InputBits

variable {I : Type} {X : I → Tree} {F : I → Presentation}
  {W : ∀ i, Affine (F i).K} {A B : ∀ i, (W i).Point} {a : I → ℕ}

theorem solve (hF : P X F) (hW : P X W) (ha : P X a) (hs : Small X a)
    (hA : P X A) (hB : P X B) :
    P X (fun i => Primary.solve (F i).p (a i) (F i).read (A i) (B i)) :=
  Program.solve (field hF) hW (prime hF) (fun i => (F i).prime_p.pos)
    (reader hF) ha hs hA hB

theorem two (hF : P X F) (hW : P X W) (ha : P X a) (hs : Small X a)
    (hA : P X A) (hB : P X B) :
    P X (fun i => solvePower 2 (a i) (A i) (B i) parityDigit) :=
  (Program.group (field hF) hW).two ha hs hA hB

end InputBits

end ECSolve.Primary
