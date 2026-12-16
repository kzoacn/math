import ECSolve.Bounds
import ECSolve.Pool
import ECSolve.TraceCRTParams

/-!
# Bit programs and size bounds for the actual table parameters

The varying powers in the common denominator have exponents linear in
the digit dimension. All remaining expressions have fixed degree in the
radix, the dimension, and the common denominator budget.
-/

namespace ECSolve.Bounds
open TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {B d k q : I → ℕ}

/-- Both the value and the cost of producing it are polynomially bounded
in the width of the encoding X. -/
structure Sized (X : I → Tree) (n : I → ℕ) : Prop where
  program : P X n
  small : Small X n

namespace Sized
variable {f g : I → ℕ}

theorem c (X : I → Tree) (n : ℕ) : Sized X (fun _ => n) :=
  ⟨P.const X n,Small.const X n⟩

theorem plus (h : Sized X f) (j : Sized X g) : Sized X (fun i => f i+g i) :=
  ⟨h.program.nadd j.program,h.small.add j.small⟩

theorem times (h : Sized X f) (j : Sized X g) : Sized X (fun i => f i*g i) :=
  ⟨h.program.nmul j.program,h.small.mul j.small⟩

theorem minus (h : Sized X f) (j : Sized X g) : Sized X (fun i => f i-g i) :=
  ⟨h.program.nsub j.program,h.small.sub g⟩

theorem top (h : Sized X f) (j : Sized X g) : Sized X (fun i => max (f i) (g i)) :=
  ⟨h.program.nmax j.program,h.small.max j.small⟩

theorem pow (h : Sized X f) (n : ℕ) : Sized X (fun i => f i^n) :=
  ⟨h.program.npow_const n,h.small.pow n⟩

theorem exp (h : Sized X f) (n : ℕ) (ht : Small X (fun i => n ^ f i)) :
    Sized X (fun i => n ^ f i) :=
  ⟨(P.const X n).npow h.program h.small,ht⟩

theorem next (h : Sized X f) : Sized X (fun i => f i+1) := h.plus (c X 1)

theorem pull {J : Type} {Y : J → Tree} {σ : J → I} (h : Sized X f)
    (hs : TraceCRT.BinaryPT.Sub X Y σ) : Sized Y (fun j => f (σ j)) :=
  ⟨h.program.pull hs,h.small.pull hs⟩

theorem cols (h : Sized X d) : Sized X (fun i => 3*d i-1) :=
  ((c X 3).times h).minus (c X 1)

theorem height (b : Sized X B) (s : Sized X d) :
    Sized X (fun i => Expand.edgeH (B i) (d i)) :=
  ((c X 100).times (s.next.pow 3)).times (b.pow 2)

theorem scan (b : Sized X B) (s : Sized X d) (a : Sized X k) :
    Sized X (fun i => Expand.edgeScan (B i) (d i) (k i)) := by
  have hh := height b s
  have ext := (((c X 20).times s).times (b.pow 2)).times (hh.pow 2)
  have shift := ((((c X 4).times s).plus s).times
    ((((c X 1).plus (b.times hh)).plus a).pow 2)).plus ext
  have tags := ((c X 3).plus ((c X 3).times s.cols)).plus ((c X 2).times (s.cols.pow 2))
  have slots := (c X 1).plus ((c X 2).times tags)
  have deg := ((c X 2).plus ((c X 3).times tags)).times shift
  exact (a.next.times deg).next.plus (a.next.times slots)

theorem cutoff (b : Sized X B) (s : Sized X d) (hs : Small X (fun i => 2^d i)) :
    Sized X (fun i => Degree.netBudget (B i) (d i)) := by
  have h₁ : Sized X (fun i => Height.cap (4*(3*d i-1)+6)) := by
    unfold Height.cap
    apply (((c X 4).times s.cols).plus (c X 6)).next.exp
    have hlow := (hs.pow_const_mul 48).mul (Small.const X (2^28))
    apply hlow.mono
    intro i
    rw [show 16 = 2^4 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : Sized X (fun i => 3^(3*d i-1-1)) := by
    apply (s.cols.minus (c X 1)).exp
    apply (hs.pow_const_mul 6).mono
    intro i
    calc
      _ ≤ (2^2)^(3*d i-1-1) := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (((c X 2).times h₁).times ((c X 13).times h₂)).times
    ((c X 8).times ((height b s).next.pow 2))

theorem prec (b : Sized X B) (s : Sized X d) (hs : Small X (fun i => 2^d i)) :
    Sized X (fun i => precision (B i) (d i)) := by
  have e := ((c X 4).times s).plus (s.times (b.pow 2))
  exact (c X 2).times ((cutoff b s hs).next.times e)

theorem pool (b : Sized X B) (s : Sized X d) (hs : Small X (fun i => 2^d i)) :
    Sized X (fun i => poolSize (B i) (d i)) :=
  (scan b s (prec b s hs)).top (((c X 2).times s.cols).plus (c X 4))

end Sized

def tableSize (q : ℕ) := poolSize (oddRadix q) (columns q)

theorem sized_radix (h : P X q) : Sized (scaled X q) (fun i => oddRadix (q i)) :=
  ⟨h.oddRadix.scaled q,Small.oddRadix X q⟩

theorem sized_columns (h : P X q) : Sized (scaled X q) (fun i => columns (q i)) :=
  ⟨h.columns.scaled q,Small.columns X q⟩

theorem small_cube (X : I → Tree) (q : I → ℕ) : Small (scaled X q) (fun i => 2^columns (q i)) :=
  (Small.two_pow_columns X q 1).congr (fun i => by rw [one_mul])

theorem sized_pool (h : P X q) : Sized (scaled X q) (fun i => tableSize (q i)) :=
  Sized.pool (sized_radix h) (sized_columns h) (small_cube X q)

theorem sized_precision (h : P X q) :
    Sized (scaled X q) (fun i => precision (oddRadix (q i)) (columns (q i))) :=
  Sized.prec (sized_radix h) (sized_columns h) (small_cube X q)

theorem pool_program {F : I → Primary.Presentation} (h : P X F) :
    let q := fun i => (F i).q
    P (scaled X q) (fun i => (F i).pool (tableSize (q i))) :=
  let ht := sized_pool (Primary.InputBits.order h)
  Primary.Presentation.pool_program (h.scaled _) ht.program ht.small

end ECSolve.Bounds
