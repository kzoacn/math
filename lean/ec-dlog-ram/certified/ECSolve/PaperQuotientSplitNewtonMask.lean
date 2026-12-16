import ECSolve.PaperQuotientSplitNewtonPhase

namespace ECSolve.FineDigits.Signed.Compress
open ShortBox Lifted Grid Newton.Formula Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication
open ECIdentity Scales Finset Windows
variable {a m g k A M D : ℕ}

def testRow (B M b : ℕ) (q : Choice g) (s : Bool) (x y : Aff k) : Aff k :=
  match q with
  | none => (y.scale 2).add ((x.add (Aff.const 1)).scale (-(b:ℚ)))
  | some j =>
    let i := if s then j.val else j.val+1
    if i ≤ g then
      (x.scale (8*M)).add (((y.scale 2).add (Aff.const 1)).scale (-((B:ℚ)^(2*i))))
    else (y.scale (-1)).add (Aff.const (-1))

theorem testRow_eq (B M b : ℕ) (q : Choice g) (s : Bool) (x y : Aff k) (t : Lattice k)
    (u v : ℤ) (hx : x.eval (embed t) = (u:ℝ)) (hy : y.eval (embed t) = (v:ℝ)) :
    (testRow B M b q s x y).eval (embed t) = (test B M b q s u v:ℝ) := by
  cases q <;> cases s <;> simp only [testRow,test] <;> (try split_ifs) <;> simp [hx,hy] <;> ring

def testWidth (B M b g H : ℕ) :=
  2*H + b*(H+1) + (8*M*H+B^(2*g)*(2*H+1)) + (H+1)

theorem test_bound {B H : ℕ} (hB : 0 < B) (M b : ℕ) (q : Choice g) (s : Bool)
    {u v : ℤ} (hu : u.natAbs ≤ H) (hv : v.natAbs ≤ H) :
    (test B M b q s u v).natAbs ≤ testWidth B M b g H := by
  have h2 : (2*v).natAbs ≤ 2*H := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left 2 hv
  unfold testWidth test
  split
  · have he := Nat.mul_le_mul_left b
      ((Int.natAbs_add_le u 1).trans (Nat.add_le_add_right hu 1))
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul (↑b:ℤ),Int.natAbs_natCast]
    omega
  · rename_i j
    dsimp only
    generalize (if s then j.val else j.val+1) = i
    split
    next hi =>
      have he := Nat.mul_le_mul (Nat.pow_le_pow_right hB (Nat.mul_le_mul_left 2 hi))
        ((Int.natAbs_add_le (2*v) 1).trans (Nat.add_le_add_right h2 1))
      have hu' := Nat.mul_le_mul_left (8*M) hu
      apply (Int.natAbs_sub_le _ _).trans
      simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      norm_num
      omega
    · apply (Int.natAbs_sub_le _ _).trans
      rw [Int.natAbs_neg]
      omega


open Digits
variable {Y d : ℕ} (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (σ : Fin (Edge.quotientCount w j.val) → Bool) (c : Coset m (2*g))
local notation "b₁" => Expand.mult w j

def span (A m g D : ℕ) := (A^2+1)^(2*g) * ((radius A m D).sqrt + carry A (cutoff A m))

def windows (A M D : ℕ) (i : Fin (Edge.quotientCount w j.val)) : Interval :=
  ⟨0,testWidth (A^2+1) M (b₁ i) g (span A m g D)+1,Nat.succ_pos _⟩

def forms (a A M : ℕ) (i : Fin (Edge.quotientCount w j.val)) : Aff (axes a m (2*g)) :=
  testRow (A^2+1) M (b₁ i) (r i) (σ i)
    (outputRow A (levels L r) (gridRow a c) (L (.inr (i,false))))
    (outputRow A (levels L r) (gridRow a c) (L (.inr (i,true))))

def read (A M : ℕ) (v : Variables a m (2*g)) (i : Fin (Edge.quotientCount w j.val)) :=
  let y := coord w j r L A (inflate c v.2) i
  test (A^2+1) M (b₁ i) (r i) (σ i) y.1 y.2

theorem forms_eq (A M : ℕ) (x : Lattice (axes a m (2*g))) (i) :
    (forms w j r L σ c a A M i).eval (embed x) =
      (read w j r L σ c A M (equiv a m (2*g) x) i:ℝ) := by
  exact testRow_eq _ _ _ _ _ _ _ _ _ _
    (outputRow_eq _ x _ _ _ (gridRow_eq x c) _) (outputRow_eq _ x _ _ _ (gridRow_eq x c) _)

theorem allowed_iff (M : ℕ) (v : Variables a m (2*g)) (ha : 0 < A)
    (hp : inflate c v.2 ∈ points r L A D) :
    allowed w j r L A M (inflate c v.2) σ ↔
      Grid.accept (windows (g:=g) w j (m:=m) A M D) (read w j r L σ c A M v) := by
  have hh (i) : (output A (levels L r) (inflate c v.2) i).natAbs ≤ span A m g D :=
    (Free.output_bound hp (levels_le L r) ha i).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (levels_le L r i)))
  constructor
  · intro h i
    refine ⟨h i,?_⟩
    have hb := test_bound (by positivity : 0 < A^2+1) M (b₁ i) (r i) (σ i)
      (hh (L (.inr (i,false)))) (hh (L (.inr (i,true))))
    change (read w j r L σ c A M v i).natAbs ≤ _ at hb
    simp only [windows]
    omega
  exact fun h i => (h i).1

end ECSolve.FineDigits.Signed.Compress
