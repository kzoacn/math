import ECSolve.Normalize
import ECSolve.TraceCRTProgram

/-!
# Encodings of long curves and affine points

The point at infinity is a single zero leaf. A finite point is a pair
of field codes. A curve stores its five coefficients in their usual order.
-/

namespace ECSolve.Normalize.Bits
open ECSolve.TraceCRT.BinaryPT WeierstrassCurve WeierstrassCurve.Affine

section Encoding

variable {K : Type} [CommRing K] [Pack K] {W : Affine K}

instance : Pack (WeierstrassCurve K) :=
  ⟨fun W => encode (W.a₁,W.a₂,W.a₃,W.a₄,W.a₆)⟩

instance : Pack W.Point :=
  ⟨fun p => match p with
    | .zero => .num 0
    | .some x y _ => .pair (encode x) (encode y)⟩

omit [CommRing K] in
theorem encode_curve (W : Affine K) :
    encode W = encode (W.a₁,W.a₂,W.a₃,W.a₄,W.a₆) := rfl

theorem encode_zero (W : Affine K) : encode (0 : W.Point) = .num 0 := rfl

theorem encode_finite {x y : K} (h : W.Nonsingular x y) :
    encode (Point.some x y h) = .pair (encode x) (encode y) := rfl

instance [FaithfulPack K] : FaithfulPack W.Point where
  inj := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨x',y',h'⟩) he
    · rfl
    · contradiction
    · contradiction
    rw [encode_finite,encode_finite,Tree.pair.injEq,encode_inj,encode_inj] at he
    exact Point.some.injEq .. |>.mpr he

instance [FaithfulPack K] : FaithfulPack (WeierstrassCurve K) where
  inj := by
    intro W V h
    rw [encode_curve,encode_curve,encode_inj] at h
    simp only [Prod.mk.injEq] at h
    exact WeierstrassCurve.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end Encoding

section Input

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    {W : ∀ i, Affine (K i)} {p : ∀ i, (W i).Point}

theorem point_bounded (W : ∀ i, Affine (K i)) (h : Bounded X K) :
    Bounded X (fun i => (W i).Point) := by
  obtain ⟨k,hk⟩ := h
  have hs := (Small.width X).cap k
  obtain ⟨l,hl⟩ := (hs.add hs).succ
  refine ⟨l,fun i v => le_trans ?_ (hl i)⟩
  cases v with
  | zero => exact Nat.succ_le_succ (Nat.zero_le _)
  | some x y _ => exact Nat.succ_le_succ (Nat.add_le_add (hk i x) (hk i y))

omit [∀ i, Field (K i)] in
theorem coefficients (h : P X W) :
    P X (fun i => ((W i).a₁,(W i).a₂,(W i).a₃,(W i).a₄,(W i).a₆)) := h

theorem point_zero (X : I → Tree) (W : ∀ i, Affine (K i)) :
    P X (fun i => (0 : (W i).Point)) :=
  P.const X (Tree.num 0)

theorem point_finite {x y : ∀ i, K i} (hx : P X x) (hy : P X y)
    (h : ∀ i, (W i).Nonsingular (x i) (y i)) :
    P X (fun i => Point.some _ _ (h i)) :=
  hx.raw.treePair hy.raw

theorem point_x (h : P X p) (hne : ∀ i, p i ≠ 0) : P X (fun i => xCoord (p i)) := by
  apply h.raw.left.of_encode
  intro i
  rw [← point_coordinates (hne i)]
  rfl

theorem point_y (h : P X p) (hne : ∀ i, p i ≠ 0) : P X (fun i => yCoord (p i)) := by
  apply h.raw.right.of_encode
  intro i
  rw [← point_coordinates (hne i)]
  rfl

end Input
end ECSolve.Normalize.Bits
