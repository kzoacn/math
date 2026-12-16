import ECSolve.ThetaJet
import ECSolve.Jacobian

/-!
# Prescribing W(2e), W(3e), W(4e) on one formal family

Multiplicative theta and the shifted Ward identity suffice. No equation
for the Tate ordinate and no identification of modular invariants is used.
-/

noncomputable section
namespace ECSolve.Chart

open PowerSeries ECIdentity.TateChange ECIdentity.TateAddition Matrix

variable {K : Type*} [Field K]

open scoped Classical in
def unit (z : K⟦X⟧) : K⟦X⟧ˣ := if h : IsUnit z then h.unit else 1

theorem unit_ok {z : K⟦X⟧} {x : K} (hx : x ≠ 0) (h : constantCoeff z = x) :
    (unit z).val = z := by
  have hh : IsUnit z := isUnit_iff_constantCoeff.mpr (h.symm ▸ isUnit_iff_ne_zero.mpr hx)
  rw [unit,dif_pos hh,IsUnit.unit_spec]

abbrev Triple (R : Type*) := Fin 3 → R

def origin (x : K) : Triple K := ![x,1,0]

def error (b : K⟦X⟧) (j : ℕ) (p : Triple K⟦X⟧) :=
  p 1 ^ (j^2-1) * p 0 ^ choose j * thetaSeries (p 2) (unit (p 0)^j) -
  b * thetaSeries (p 2) (unit (p 0)) ^ (j^2)

theorem start {x : K} (hx : Seed x) {p : Triple K⟦X⟧}
    (h : Lift.Start (origin x) p) {b : K⟦X⟧} {j : ℕ} (hb : constantCoeff b = initial x j) :
    constantCoeff (error b j p) = 0 := by
  have hu : constantCoeff (p 0) = x := h 0
  have hg : constantCoeff (p 1) = 1 := h 1
  have ht : constantCoeff (p 2) = 0 := h 2
  simp only [error,map_sub,map_mul,map_pow,hg,hu,hb,theta_constant ht,Units.val_pow_eq_pow_val,
    unit_ok hx.live hu,one_pow,one_mul,initial]
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hx.unit), sub_self]

theorem first_variation {x : K} (hx : Seed x) {p q : Triple K⟦X⟧} {d : Triple K}
    {n : ℕ} (h : ∀ i, Jet n (p i) (q i) (origin x i) (d i))
    {b : K⟦X⟧} {j : ℕ} (hb : constantCoeff b = initial x j) :
    Jet n (error b j p) (error b j q) 0 (linear x j d) := by
  have hu : Jet n (p 0) (q 0) x (d 0) := h 0
  have hg : Jet n (p 1) (q 1) 1 (d 1) := h 1
  have ht : Jet n (p 2) (q 2) 0 (d 2) := h 2
  have hU : Jet n (unit (p 0)).val (unit (q 0)).val x (d 0) := by
    rw [unit_ok hx.live hu.left,unit_ok hx.live hu.right]
    exact hu
  have hV : Jet n (unit (p 0)^j).val (unit (q 0)^j).val (x^j) ((j:K)*x^(j-1)*d 0) := by
    simp only [Units.val_pow_eq_pow_val]
    exact hU.pow j
  have ha := ((hg.pow (j^2-1)).mul (hu.pow (choose j))).mul (ThetaJet.theta ht hV)
  have hz := (Jet.fixed (n := n) hb).mul ((ThetaJet.theta ht hU).pow (j^2))
  have he := ha.sub hz
  have heq : x^choose j * (1-x^j) - initial x j * (1-x)^(j^2) = 0 := by
    rw [initial,div_mul_cancel₀ _ (pow_ne_zero _ hx.unit),sub_self]
  simp only [one_pow,one_mul,mul_one,zero_mul,zero_add,heq] at he
  exact he

def system {x : K} (hx : Seed x) (b : Triple K⟦X⟧)
    (hb : ∀ i : Fin 3, constantCoeff (b i) = initial x (i.val+2)) : Lift.System (Fin 3) K where
  base := origin x
  eval p i := error (b i) (i.val+2) p
  jac := (jac x).mulVec
  onto := hx.surj
  start _ h i := start hx h (hb i)
  jet _ _ _ _ d h i := by
    rw [← jac_apply hx.live hx.unit]
    exact first_variation hx h (hb i)

/-- Raw data for one common degeneration. -/
structure Model (x : K) (b : Triple K⟦X⟧) where
  U : K⟦X⟧ˣ
  g : K⟦X⟧ˣ
  t : K⟦X⟧
  hu : constantCoeff U.val = x
  hg : constantCoeff g.val = 1
  ht : constantCoeff t = 0
  value : ∀ i : Fin 3, let j := i.val+2
    g.val^(j^2-1) * U.val^choose j * thetaSeries t (U^j) =
      b i * thetaSeries t U ^ (j^2)

/-- A verified coefficient recursion using the same three by three matrix at
every order. The three prescribed series may be arbitrary past degree zero. -/
def parameters {x : K} (hx : Seed x) (b : Triple K⟦X⟧)
    (hb : ∀ i : Fin 3, constantCoeff (b i) = initial x (i.val+2)) : Model x b := by
  let S := system hx b hb
  let p := S.solution
  have hu : constantCoeff (p 0) = x := S.starts 0
  have hg : constantCoeff (p 1) = 1 := S.starts 1
  have ht : constantCoeff (p 2) = 0 := S.starts 2
  refine ⟨unit (p 0),unit (p 1),p 2,?_,?_,ht,fun i => ?_⟩
  · rw [unit_ok hx.live hu,hu]
  · rw [unit_ok one_ne_zero hg,hg]
  dsimp only
  rw [unit_ok hx.live hu,unit_ok one_ne_zero hg]
  exact sub_eq_zero.mp (congrFun S.solves i)

end ECSolve.Chart
