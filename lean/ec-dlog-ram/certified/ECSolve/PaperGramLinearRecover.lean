import ECSolve.PaperGramLinearEval

/-! One quadratic parent step. Only the diagonal and the chosen column
of Gram queries need certified linear tables. -/
noncomputable section
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication
open scoped ComplexConjugate
variable {d : ℕ} {τ : Period d} {C : Fin d → Vec d}

def child (τ : Period d) (C : Fin d → Vec d) (a b : Vec d) (c : ℝ) (i : Bits d) :=
  series (scale 4 τ) (half (a-bits i)) (quadratic C (childLinear C b i)
    (parent C b c (bits i)))

def queriesOK (τ : Period d) (C : Fin d → Vec d) (a b : Vec d) (c : ℝ)
    (i j : Bits d) (z : Bits d → Query (d+d)) (t V : ℕ) :=
  let x := half (a-bits i)
  let y := half (a-bits j)
  let u := childLinear C b i
  let v := childLinear C b j
  let s := parent C b c (bits i) - parent C b c (bits j)
  ∀ ρ : Bits d, (z ρ).Certified (gramPeriod τ C)
    (center C x y (half (u+v-bits ρ))) (linear C x y (half (u-v+bits ρ)))
    (gramFactor τ x y (half (u-v+bits ρ)) s) t V

theorem child_error (ht : PositiveImag τ) (h : ∀ i j, C i j = C j i)
    (a b : Vec d) (c : ℝ) (i j : Bits d) {z : Bits d → Query (d+d)} {t V : ℕ}
    (ha : ‖amplitude (scale 2 τ)‖ ≤ 2^V) (hz : queriesOK τ C a b c i j z t V) :
    ‖toC (gramAnswer z t V) - child τ C a b c i * conj (child τ C a b c j)‖ ≤
      1/(2:ℝ)^t :=
  gramAnswer_error ht h _ _ _ _ _ _ z t V ha hz

def tolerance (m d : ℕ) : ℝ := 1/2^(m+d+4)

theorem tolerance_sq (m d : ℕ) :
    tolerance m d ^ 2 / 4 = 1/(2:ℝ)^(2*m+2*d+10) := by
  rw [show 2*m+2*d+10 = (m+d+4)*2+2 by omega,pow_add,pow_mul,tolerance]
  field_simp
  ring

theorem recover (ht : PositiveImag τ) (h : ∀ i j, C i j = C j i)
    (a b : Vec d) (c : ℝ) (m V : ℕ)
    (ha : ‖amplitude (scale 2 τ)‖ ≤ 2^V)
    (diag col : Bits d → Bits d → Query (d+d)) (i : Bits d)
    (hd : ∀ j, queriesOK τ C a b c j j (diag j) (2*m+2*d+10) V)
    (hc : ∀ j, queriesOK τ C a b c j i (col j) (2*m+2*d+10) V)
    (hmax : ∀ j, (gramAnswer (diag j) (2*m+2*d+10) V).1 ≤
      (gramAnswer (diag i) (2*m+2*d+10) V).1)
    (v : ℂ) (hv : ‖v - child τ C a b c i‖ ≤ 1/(2:ℝ)^(m+d+6)) :
    let t := 2*m+2*d+10
    let G := fun j => toC (gramAnswer (col j) t V)
    let D := fun j => (toC (gramAnswer (diag j) t V)).re
    ‖(if D i ≤ 4*tolerance m d^2 then 0 else (∑ j, G j) / conj v) -
      series τ a (parent C b c)‖ ≤ 1/(2:ℝ)^(m+2) := by
  intro t G D
  have ht' : 0 < tolerance m d := by unfold tolerance; positivity
  have hv' : ‖v - child τ C a b c i‖ ≤ tolerance m d / 4 := by
    refine hv.trans_eq ?_
    rw [show m+d+6 = (m+d+4)+2 by omega,pow_add,tolerance]
    field_simp
    ring
  rw [split_quadratic ht h]
  refine (Phase.gram_recover ht' (child τ C a b c) D i ?_ ?_ G v ?_ hv').trans ?_
  · intro j
    exact Rat.cast_le.mpr (hmax j)
  · intro j
    have he := (Complex.abs_re_le_norm _).trans (child_error ht h a b c j j ha (hd j))
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.sub_re,Complex.ofReal_re] at he
    rw [tolerance_sq]
    exact he
  · intro j
    rw [tolerance_sq]
    exact child_error ht h a b c j i ha (hc j)
  · unfold tolerance
    rw [pow_add,pow_add,pow_add]
    field_simp
    norm_num

end ECSolve.Gaussian.Gram
