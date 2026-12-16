import ECSolve.PrimaryVectorProgram
import ECSolve.NormalizePack

/-!
# Explicit finite fields and smooth Weierstrass inputs

A presentation is encoded by the prime and the coefficient list of a
monic irreducible polynomial in ascending order. The degree is recovered
from the length. The field elements are fixed-length coefficient vectors.
A curve input includes the presentation, five Weierstrass coefficients
and two points, allowing either point to be the identity.
-/

namespace ECSolve.Primary

open ECSolve.TraceCRT BinaryPT WeierstrassCurve

structure Presentation where
  p : ℕ
  [prime : Fact p.Prime]
  degree : ℕ
  modulus : BinaryCircle.Rabin.Modulus (ZMod p) degree

attribute [instance] Presentation.prime

namespace Presentation

variable (B : Presentation)

abbrev K := B.modulus.Extension

def q : ℕ := B.p ^ B.degree

theorem prime_p : B.p.Prime := B.prime.out

theorem degree_pos : 0 < B.degree := B.modulus.pos

theorem card : Fintype.card B.K = B.q := by
  exact B.modulus.card.trans (by rw [ZMod.card]; rfl)

/-- The zeroth coefficient gives a retraction on the prime field. -/
def read (x : B.K) : ℕ := (x.coeffs ⟨0,B.degree_pos⟩).val

theorem read_lt (x : B.K) : B.read x < B.p := ZMod.val_lt _

theorem read_cast (n : ℕ) (hn : n < B.p) : B.read (n:B.K) = n := by
  rw [read,← map_natCast (algebraMap (ZMod B.p) B.K) n]
  change ((BinaryCircle.VectorField.constant B.modulus.cs B.degree (n:ZMod B.p)).coeffs
    ⟨0,B.degree_pos⟩).val = n
  rw [BinaryCircle.VectorField.constant,BinaryCircle.VectorField.coeffs_ofFn,
    if_pos rfl,ZMod.val_natCast_of_lt hn]

instance : Pack Presentation := ⟨fun M => encode (M.p,M.modulus.cs)⟩

theorem encode_eq : encode B = encode (B.p,B.modulus.cs) := rfl

instance : FaithfulPack Presentation where
  inj := by
    rintro @⟨p,hp,d,M⟩ @⟨p',hp',d',N⟩ h
    obtain ⟨he,hc⟩ := Tree.pair.inj h
    obtain rfl : p = p' := Tree.num.inj he
    have hcs : M.cs = N.cs := encode_injective hc
    have hd : d = d' := Nat.succ.inj (M.length.symm.trans
      ((congrArg List.length hcs).trans N.length))
    subst d'
    cases M
    cases N
    cases hcs
    rfl

end Presentation

structure CurveInput where
  presentation : Presentation
  W : Affine presentation.K
  smooth : W.Δ ≠ 0
  P : W.Point
  Q : W.Point

namespace CurveInput

variable (D : CurveInput)

abbrev K := D.presentation.K
abbrev p := D.presentation.p
abbrev q := D.presentation.q

instance : Pack CurveInput := ⟨fun i => encode (i.presentation,i.W,i.P,i.Q)⟩

theorem encode_eq : encode D = encode (D.presentation,D.W,D.P,D.Q) := rfl

def word : Tree := encode D

instance : FaithfulPack CurveInput where
  inj := by
    rintro ⟨B,W,h,P,Q⟩ ⟨B',W',h',P',Q'⟩ he
    obtain ⟨hb,hw⟩ := Tree.pair.inj he
    obtain rfl : B = B' := encode_injective hb
    obtain ⟨hc,ht⟩ := Tree.pair.inj hw
    obtain rfl : W = W' := encode_injective hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (P,Q) = (P',Q') from encode_injective ht)
    rfl

end CurveInput

namespace InputBits

variable {I : Type} {X : I → Tree} {B : I → Presentation} {D : I → CurveInput}

theorem prime (h : P X B) : P X (fun i => (B i).p) := h.raw.left

theorem modulus (h : P X B) : P X (fun i => (B i).modulus.cs) := h.raw.right

theorem degree (h : P X B) : P X (fun i => (B i).degree) :=
  (modulus h).length.pred.congr fun i => by rw [(B i).modulus.length,Nat.pred_succ]

theorem degree_small (h : P X B) : Small X (fun i => (B i).degree) :=
  (modulus h).length_small.pred.congr fun i => by rw [(B i).modulus.length,Nat.pred_succ]

theorem field (h : P X B) : PField X (fun i => (B i).K) :=
  (PField.zmod (prime h)).extensionOfCoeffs (fun i => (B i).modulus) (modulus h)
    ((prime h).congr fun _ => (ZMod.card _).symm)

theorem order (h : P X B) : P X (fun i => (B i).q) :=
  (prime h).npow (degree h) (degree_small h)

theorem reader (_h : P X B) : PF X (fun i => (B i).read) := by
  intro J Y σ _ x hx
  have hz : P Y (fun j => (⟨0,(B (σ j)).degree_pos⟩ : Fin (B (σ j)).degree)) :=
    P.const Y 0
  exact (hx.vectorCoeff hz).zval

theorem presentation (h : P X D) : P X (fun i => (D i).presentation) := h.raw.left

theorem curve (h : P X D) : P X (fun i => (D i).W) := h.raw.right.left

theorem base (h : P X D) : P X (fun i => (D i).P) := h.raw.right.right.left

theorem target (h : P X D) : P X (fun i => (D i).Q) := h.raw.right.right.right

theorem input : P CurveInput.word id := P.input CurveInput.word

end InputBits

end ECSolve.Primary
