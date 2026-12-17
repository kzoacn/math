import ECSolve.IntegralAxisPack
import ECSolve.GaussState

/-!
# Rational state and path codes for Gaussian transport

An elementary move stores exactly the two supplied integer matrices,
one shift matrix, or the rotation tag. A rational state stores the two
dense coordinate vectors and a rational phase.
-/

namespace ECSolve.Integral

open ECSolve.Gauss ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT

variable {d : ℕ}

instance : Pack (Basis d) := ⟨fun S => encode (S.U, S.W)⟩

instance : FaithfulPack (Basis d) where
  inj := by
    rintro ⟨U,W⟩ ⟨V,Z⟩ h
    have he : (U,W) = (V,Z) := encode_injective h
    cases he
    rfl

def moveCode : Move d → Option (Basis d ⊕ ZMat d)
  | .basis S => some (.inl S)
  | .shift H => some (.inr H)
  | .rotate => none

def readMove : Option (Basis d ⊕ ZMat d) → Move d
  | some (.inl S) => .basis S
  | some (.inr H) => .shift H
  | none => .rotate

theorem readMove_code (m : Move d) : readMove (moveCode m) = m := by
  cases m <;> rfl

instance : Pack (Move d) := ⟨fun m => encode (moveCode m)⟩

instance : FaithfulPack (Move d) where
  inj := by
    intro m n h
    have he : moveCode m = moveCode n := encode_injective h
    exact (readMove_code m).symm.trans ((congrArg readMove he).trans (readMove_code n))

instance : Pack (QPoint d) := ⟨fun p => encode (p.a,p.w,p.φ)⟩

instance : FaithfulPack (QPoint d) where
  inj := by
    rintro ⟨a,w,r⟩ ⟨b,u,s⟩ h
    have he : (a,w,r) = (b,u,s) := encode_injective h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    rfl

theorem basis_width (S : Basis d) :
    (encode S).width = (encode S.U).width + (encode S.W).width + 1 := rfl

theorem move_basis_width (S : Basis d) :
    (encode (Move.basis S)).width = (encode S).width + 4 := by
  change (encode (some (Sum.inl S : Basis d ⊕ ZMat d))).width = _
  rw [width_encode_some, width_encode_inl]

theorem move_shift_width (H : ZMat d) :
    (encode (Move.shift H)).width = (encode H).width + 5 := by
  change (encode (some (Sum.inr H : Basis d ⊕ ZMat d))).width = _
  rw [width_encode_some, width_encode_inr]

theorem move_rotate_width (d : ℕ) :
    (encode (Move.rotate (d := d))).width = 1 := rfl

theorem point_width (p : QPoint d) :
    (encode p).width = (encode p.a).width +
      ((encode p.w).width + (encode p.φ).width + 1) + 1 := rfl

namespace Program

variable {I : Type} {X : I → Tree} {d : I → ℕ}
    {M N : ∀ i, ZMat (d i)} {S : ∀ i, Basis (d i)}
    {m : ∀ i, Move (d i)} {p : ∀ i, QPoint (d i)}
    {a w : ∀ i, Ax (d i) → ℚ} {φ : I → ℚ}

theorem basis_make (hM : P X M) (hN : P X N) :
    P X (fun i => (⟨M i,N i⟩ : Basis (d i))) := hM.pair hN

theorem basis_U (hS : P X S) : P X (fun i => (S i).U) := P.of_raw hS.raw.left

theorem basis_W (hS : P X S) : P X (fun i => (S i).W) := P.of_raw hS.raw.right

theorem move_basis (hS : P X S) : P X (fun i => Move.basis (S i)) :=
  (P.inl (B := fun i => ZMat (d i)) hS).some

theorem move_shift (hM : P X M) : P X (fun i => Move.shift (M i)) :=
  (P.inr (A := fun i => Basis (d i)) hM).some

theorem move_rotate (X : I → Tree) (d : I → ℕ) :
    P X (fun i => Move.rotate (d := d i)) :=
  P.none X (fun i => Basis (d i) ⊕ ZMat (d i))

theorem move_code (hm : P X m) : P X (fun i => moveCode (m i)) := hm

theorem point_make (ha : P X a) (hw : P X w) (hφ : P X φ) :
    P X (fun i => (⟨a i,w i,φ i⟩ : QPoint (d i))) := ha.pair (hw.pair hφ)

theorem point_a (hp : P X p) : P X (fun i => (p i).a) := P.of_raw hp.raw.left

theorem point_w (hp : P X p) : P X (fun i => (p i).w) := P.of_raw hp.raw.right.left

theorem point_phase (hp : P X p) : P X (fun i => (p i).φ) := P.of_raw hp.raw.right.right

end Program
end ECSolve.Integral
