import ECSolve.PaperUniformizerCoeffExplicit
import ECSolve.PaperQuotientSplitSeparated

namespace ECSolve.FineDigits.Newton.Formula
open ShortBox.Lifted.Grid Signed
variable {m g n h k : ℕ}

def remap (f : ℤ → ℤ) (p : Point m g) : Point m g :=
  (fun j => (f ∘ (p.1 j).1,f ∘ (p.1 j).2),f ∘ p.2)

theorem flat_remap (f : ℤ → ℤ) (p : Point m g) (i : Axis m g) :
    flat (remap f p) i = f (flat p i) := by
  rcases i with ⟨i,_|_,j⟩|j <;> rfl

def high (p : Point m g) := remap (fun z => z/2) p
def parity (p : Point m g) := remap (fun z => z%2) p

theorem output_decompose (A : ℕ) (d : Fin m → ℕ) (p : Point m g) (i : Fin m) :
    output A d p i = 2*output A d (high p) i + output A d (parity p) i := by
  induction g generalizing d with
  | zero =>
    change p.2 i = 2*(p.2 i/2) + p.2 i%2
    omega
  | succ g ih =>
    simp only [output,ShortBox.Lifted.Grid.join,show tail (high p) = high (tail p) from rfl,
      show tail (parity p) = parity (tail p) from rfl]
    split
    · exact ih _ _
    · rw [ih (ShortBox.Lifted.Grid.lower d) (tail p)]
      have h₁ : (p.1 0).1 i = 2*((high p).1 0).1 i + ((parity p).1 0).1 i := by
        simp only [high,remap,Function.comp_apply,parity]
        omega
      have h₂ : (p.1 0).2 i = 2*((high p).1 0).2 i + ((parity p).1 0).2 i := by
        simp only [high,remap,Function.comp_apply,parity]
        omega
      rw [h₁,h₂]
      ring

theorem parity_small (p : Point m g) (i : Axis m g) : (flat (parity p) i).natAbs ≤ 1 := by
  rw [parity,flat_remap]
  omega

theorem output_small (A : ℕ) (d : Fin m → ℕ) (s : Point m g)
    (hs : ∀ i, (flat s i).natAbs ≤ 1) (i : Fin m) :
    (output A d s i).natAbs ≤ 2^coordWeight A g := by
  let e := Fintype.equivFin (Axis m g)
  let x := flat s ∘ e.symm
  have hx (j) : x (e j) = flat s j := by simp [x]
  rw [← coordinate_eval A e d i s x hx]
  exact (bound x (fun j => (hs _).trans (by decide : 1 ≤ 2)) _).trans
    (Nat.pow_le_pow_right (by decide) (coordinate_weight ..))

def lifted (A : ℕ) (d : Fin m → ℕ) (e : Axis m g → Fin n) (s : Point m g)
    (i : Fin m) (halve : Bool) :=
  let u := coordinate A e d i
  let z := output A d s i
  if halve then add u (lit (halfIndex z)) else add (mul (lit 2) u) (lit z)

theorem lifted_eval (A : ℕ) (d : Fin m → ℕ) (e : Axis m g → Fin n) (p : Point m g)
    (x : Fin n → ℤ) (hx : ∀ j, x (e j) = flat (high p) j) (i : Fin m) (b : Bool) :
    eval x (lifted A d e (parity p) i b) =
      if b then halfIndex (output A d p i) else output A d p i := by
  cases b <;> simp only [lifted,Bool.false_eq_true,ite_false,ite_true,eval,
    coordinate_eval A e d i (high p) x hx,halfIndex]
  · exact (output_decompose A d p i).symm
  · rw [output_decompose A d p i]
    omega

theorem lifted_poly (A : ℕ) (d : Fin m → ℕ) (e : Axis m g → Fin n) (s : Point m g)
    (i : Fin m) (b : Bool) : Degree 1 (lifted A d e s i b) := by
  cases b
  · exact ((coordinate_poly A e d i).const_mul 2).add (ECIdentity.Joint.Poly.const _)
  · exact (coordinate_poly A e d i).add (ECIdentity.Joint.Poly.const _)

theorem lifted_weight (A : ℕ) (d : Fin m → ℕ) (e : Axis m g → Fin n) (s : Point m g)
    (hs : ∀ j, (flat s j).natAbs ≤ 1) (i : Fin m) (b : Bool) :
    (lifted A d e s i b).weight ≤ 2*coordWeight A g+5 := by
  have ht := output_small A d s hs i
  have hl (z : ℤ) (hz : z.natAbs ≤ 2^coordWeight A g) : z.natAbs.log2 ≤ coordWeight A g := by
    by_cases h : z.natAbs = 0
    · simp [h]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le h).trans hz)
  have hh := hl _ ht
  have hv := hl (halfIndex (output A d s i)) (by unfold halfIndex; omega)
  have := coordinate_weight A e d i
  cases b <;> simp [lifted,weight] <;> omega

variable (q : Fin k → Choice g) (L : Layout (Slots h q) (Fin k) m) (A : ℕ)
  (e : Axis m (2*g) → Fin n)

def gridOrd (s : Point m (2*g)) (i : Fin h) :=
  lifted A (levels L q) e s (L (.inl (.inl i))) false

def gridPiece (s : Point m (2*g)) (j : Fin k) : Piece n :=
  let u := lifted A (levels L q) e s
  let i := L (.inr (j,false))
  let y := u (L (.inr (j,true))) false
  if hj : (q j).isSome then
    ⟨true,u (L (.inl (.inr ⟨j,hj⟩))) false,u i false,y⟩
  else ⟨false,u i true,u i false,y⟩

theorem grid_poly (s : Point m (2*g)) :
    (∀ i, Degree 1 (gridOrd q L A e s i)) ∧ (∀ j, (gridPiece q L A e s j).Linear) := by
  refine ⟨fun _ => lifted_poly ..,fun j => ?_⟩
  simp only [gridPiece]
  split <;> simp only [Piece.Linear] <;> exact ⟨lifted_poly ..,lifted_poly ..,lifted_poly ..⟩

theorem grid_weight (s : Point m (2*g)) (hs : ∀ i, (flat s i).natAbs ≤ 1) :
    let w := 2*coordWeight A (2*g)+5
    (∀ i, (gridOrd q L A e s i).weight ≤ w) ∧ (∀ j, (gridPiece q L A e s j).Small w) := by
  have ht := lifted_weight A (levels L q) e s hs
  refine ⟨fun _ => ht _ _,fun j => ?_⟩
  simp only [gridPiece]
  split <;> simp only [Piece.Small] <;> exact ⟨ht _ _,ht _ _,ht _ _⟩

theorem grid_eval (p : Point m (2*g)) (x : Fin n → ℤ)
    (hx : ∀ i, x (e i) = flat (high p) i) :
    let z := (pack L).symm (output A (levels L q) p)
    (∀ i, eval x (gridOrd q L A e (parity p) i) = z.1 (.inl i)) ∧
    (∀ j, let r := gridPiece q L A e (parity p) j
      r.cone = (q j).isSome ∧ eval x r.nu = (z.2 j).1 ∧ eval x r.y = (z.2 j).2 ∧
      eval x r.l = if hj : (q j).isSome then z.1 (.inr ⟨j,hj⟩) else halfIndex (z.2 j).1) := by
  refine ⟨fun i => lifted_eval A (levels L q) e p x hx _ false,fun j => ?_⟩
  by_cases hj : (q j).isSome <;>
    simp [gridPiece,hj,lifted_eval A (levels L q) e p x hx,pack]

end ECSolve.FineDigits.Newton.Formula
