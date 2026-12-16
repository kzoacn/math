import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Integer quadratic phases on half-open boxes

The modulus may be even. No symmetry, sign or divisibility condition
is imposed on the coefficient array. Zero-length sides and dimension
zero use the ordinary empty sum and empty product conventions.
-/

namespace ECSolve.Scalar

structure Phase (d : ℕ) where
  lo : Fin d → ℤ
  len : Fin d → ℕ
  m : ℕ
  Q : Fin d → Fin d → ℤ
  L : Fin d → ℤ
  c : ℤ

variable {d : ℕ}

noncomputable def Phase.box (P : Phase d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i => Finset.Ico (P.lo i) (P.lo i + P.len i))

def Phase.eval (P : Phase d) (z : Fin d → ℤ) : ℤ :=
  P.c + (∑ i, P.L i * z i) + ∑ i, ∑ j, P.Q i j * z i * z j

noncomputable def Phase.total (P : Phase d) : ℂ :=
  ∑ z ∈ P.box, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (P.eval z : ℂ) / P.m)

noncomputable def dyadic (r : ℕ) (w : ℤ × ℤ) : ℂ :=
  ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I) / 2^r

def Phase.Accurate (P : Phase d) (b : ℕ) (w : ℤ × ℤ) : Prop :=
  ‖dyadic (b+2) w - P.total‖ ≤ 1 / 2^b

abbrev Solver := ∀ {d : ℕ}, Phase d → ℕ → ℤ × ℤ

def Valid (run : Solver) : Prop :=
  ∀ {d : ℕ} (P : Phase d) (b : ℕ), 0 < P.m → P.Accurate b (run P b)

end ECSolve.Scalar
