import ECSolve.PaperSphereWeightInputs
namespace ECSolve.FineDigits.SphereGrid
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset ShortBox Lifted
open Signed.Compress Newton.Formula PaperRate TraceCRT.BinaryPT Primary ECIdentity Digits
open PaperRate.LiftedSearch Teich
variable {a m g n ℓ k H B u : ℕ}

open Window
def formBound (u : ℕ) :=
  (u*u+(u+1+u+1)+1)*u + testHeight u u (outputHeight u (2*u))

def phaseBound (u : ℕ) :=
  (u+(3+(u^2+2)+1)+1)*RAM.dimCount u (Newton.Formula.axes u u (2*u))

def periodBound (u : ℕ) := 8*(2*u+2)*(u+1)
def squareBound (u : ℕ) := u+(u+1)+(u+2)
def quadBound (u : ℕ) :=
  let t := u+2
  let p := periodBound u
  (u+u+phaseBound u) + ((p+p+((t+t+(t+t)+1)+1)*(u+(u+u))+1)*(2*u+2)) + 1

theorem low_source {z : ℕ → ℕ → ℕ} (h : Low z) :
    Low (fun p q => formBound (z p q) + squareBound (z p q) + quadBound (z p q)) := by
  have c := Low.const
  have x := (c 2).mul h
  have y := x.add (c 2)
  have t := h.add (c 2)
  have ix := (((h.mul h).add (((h.add (c 1)).add h).add (c 1))).add (c 1)).mul h
  have o := (c 2).add ((x.add (c 6)).mul x)
  have f := ix.add (((((c 2).mul o).add (h.mul x)).add h).add (c 8))
  have s := (h.add (h.add (c 1))).add t
  have p := ((c 8).mul y).mul (h.add (c 1))
  have q := ((h.add (((c 3).add ((h.pow 2).add (c 2))).add (c 1))).add (c 1)).mul
    (SphereCRT.low_dim h h h)
  have v := (((t.add t).add (t.add t)).add (c 1)).add (c 1)
  exact (f.add s).add ((((h.add h).add q).add
    ((((p.add p).add (v.mul (h.add (h.add h)))).add (c 1)).mul y)).add (c 1))

theorem square_height {A V J s : ℕ} (l : Grid.Weights A m) (c : Coset m (2*g))
    (hs : s ≤ u) (hJ : J ≤ Sphere.radius B a) (hR : Sphere.radius B a ≤ u)
    (hV : V ≤ u) (hc : ShortBox.cutoff A m ≤ u) :
    (rowSquares (scales l V J (2*g)) (rows a B c) s).Height (squareBound u) := by
  have hw (i) : (scales l V J (2*g) i).width ≤ u+1 := by
    cases i using Fin.cases
    · simpa [scales] using hJ.trans hR
    next i => cases i using Fin.cases <;> simp [scales,Grid.axes,hV,hc]
  refine ⟨fun i => ?_, fun i => (rows_height c (hR.trans Nat.lt_two_pow_self.le) _ _).mono
    (by unfold squareBound; omega)⟩
  exact (LLL.rb_div (LLL.rb_nat (hs.trans Nat.lt_two_pow_self.le))
    (LLL.rb_nat ((hw _).trans Nat.lt_two_pow_self.le))).mono (Nat.le_add_right ..)

theorem rowPhase_height {A V J : ℕ} (l : Grid.Weights A m) (c : Coset m (2*g))
    (ha : a ≤ u) (hm : m ≤ u) (hg : g ≤ u)
    (hJ : J ≤ Sphere.radius B a) (hR : Sphere.radius B a ≤ u)
    (hV : V ≤ u) (hc : ShortBox.cutoff A m ≤ u) (i : Damping.Frequency (scales l V J (2*g))) :
    let t := u+2
    let p := periodBound u
    (rowPhase (scales l V J (2*g)) (rows a B c) i).Height
      ((p+p+((t+t+(t+t)+1)+1)*(u+(u+u))+1)*(2*u+2)) := by
  intro t p
  have hw (j) : (scales l V J (2*g) j).width ≤ u+1 := by
    cases j using Fin.cases
    · simpa [scales] using hJ.trans hR
    next j => cases j using Fin.cases <;> simp [scales,Grid.axes,hV,hc]
  have hp (j) : (scales l V J (2*g) j).period (2*g+2) ≤ p := by
    unfold p periodBound Damping.Axis.period
    exact Nat.mul_le_mul (by gcongr; omega) (hw j)
  have hr := rows_height c (hR.trans Nat.lt_two_pow_self.le)
  refine (Quad.Height.sum (H:=p+p+((t+t+(t+t)+1)+1)*(a+(m+m))) fun j =>
    (Quad.Height.sum fun k => Quad.Height.product (hr j k) (hr j k)).scale
      (LLL.rb_div (LLL.rb_nat (((i j).val_lt.le.trans (hp j)).trans Nat.lt_two_pow_self.le))
        (LLL.rb_nat ((hp j).trans Nat.lt_two_pow_self.le)))).mono ?_
  gcongr

end ECSolve.FineDigits.SphereGrid
