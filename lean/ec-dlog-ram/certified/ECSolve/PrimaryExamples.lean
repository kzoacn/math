import ECSolve.PrimaryMinimum
import ECSolve.PrimaryStandalone
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Small, executable checks of the input and output conventions

A successful short order scan supplies a base annihilator. This avoids
the geometric point count for the examples but still exercises the
primary split, the characteristic-p digit routines and both CRT merges.
The output agrees with the general reference algorithm on every input.
-/

namespace ECSolve.Primary.Examples

open ECSolve.TraceCRT BinaryPT WeierstrassCurve Affine BinaryTwo.Synthetic Polynomial

private theorem base_only {D : CurveInput} {n a b m : ℕ} (h : Split D.p n a b m)
    (hp : n • D.P = 0) :
    finish D a b m (Normalize.inputOdd (D.project (2^a * D.p^b)) m) = reference D := by
  have hcast : (m : D.K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff D.K D.p]
    exact D.presentation.prime_p.coprime_iff_not_dvd.mp h.primeFree
  have hz : m • ((2^a * D.p^b) • D.P) = 0 := by
    rw [← mul_smul,Nat.mul_comm,h.product,hp]
  have hr := Normalize.inputOdd_correct (D.project (2^a * D.p^b)) h.odd hcast hz
  exact (finish_correct h hp hr).unique (reference_correct D)

theorem decode_base {D : CurveInput} {n : ℕ} (hn : 0 < n) (hp : n • D.P = 0) :
    decode (fun _ => n) Normalize.inputOdd D = reference D :=
  base_only (split_spec D.presentation.prime_p hn) hp

/-- Select an annihilator by a short scan if it succeeds. -/
def run (D : CurveInput) : Answer :=
  match Normalize.shortOrder D.P D.q.size with
  | some n => decode (fun _ => n) Normalize.inputOdd D
  | none => reference D

theorem run_eq (D : CurveInput) : run D = reference D := by
  rw [run]
  split
  next n he =>
    obtain ⟨ho,hn,_⟩ := Normalize.shortOrder_some he
    exact decode_base hn (by rw [ho,addOrderOf_nsmul_eq_zero])
  rfl

theorem run_correct (D : CurveInput) : Correct D.P D.Q (run D) := by
  rw [run_eq]
  exact reference_correct D

theorem shortest_result : result CurveInput.shortest = some 0 :=
  (result_some _ _).mpr ⟨zero_smul ℕ CurveInput.shortest.P,fun _ _ => Nat.zero_le _⟩

/-- A binary string for use in a small diagnostic. -/
def bitString (w : List Bool) : String := String.ofList (w.map fun b => if b then '1' else '0')

/-- Check the affine equation before constructing its point. -/
def point? {K : Type} [Field K] [DecidableEq K] {W : Affine K} (hd : W.Δ ≠ 0)
    (v : Option (K × K)) : Option W.Point :=
  match v with
  | none => some 0
  | some (x,y) =>
    if h : y^2 + W.a₁*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ then
      some (.some x y ((equation_iff_nonsingular_of_Δ_ne_zero hd).mp ((equation_iff ..).mpr h)))
    else none

def input? (B : Presentation) (W : Affine B.K) (A R : Option (B.K × B.K)) :
    Option CurveInput :=
  if hd : W.Δ ≠ 0 then do
    let P ← point? hd A
    let Q ← point? hd R
    return ⟨B,W,hd,P,Q⟩
  else none

private theorem degree_spec {K : Type} [Field K] {xs : List K} {d : ℕ}
    (h : xs.length = d+1) (ht : xs[d]? = some 1) :
    (poly xs).Monic ∧ (poly xs).natDegree = d := by
  have hc : (poly xs).coeff d = 1 := by rw [coeff_poly,ht];rfl
  have he : (poly xs).natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (hc ▸ one_ne_zero)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_poly,List.getElem?_eq_none (by omega)]
    rfl
  exact ⟨by rw [Monic,leadingCoeff,he,hc],he⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def field25 : Presentation :=
  let xs : List (ZMod 5) := [2,0,1]
  let h := degree_spec (xs := xs) (d := 2) rfl rfl
  { p := 5, degree := 2, modulus := {
    cs := xs, monic := h.1, degree := h.2, length := rfl
    irreducible := by
      apply irreducible_of_degree_le_three_of_not_isRoot
      · rw [h.2]; decide
      simp only [IsRoot.def,xs,poly,eval_add,eval_mul,eval_X,eval_C,eval_zero]
      decide
  } }

def field27 : Presentation :=
  let xs : List (ZMod 3) := [1,2,0,1]
  let h := degree_spec (xs := xs) (d := 3) rfl rfl
  { p := 3, degree := 3, modulus := {
    cs := xs, monic := h.1, degree := h.2, length := rfl
    irreducible := by
      apply irreducible_of_degree_le_three_of_not_isRoot
      · rw [h.2]; decide
      simp only [IsRoot.def,xs,poly,eval_add,eval_mul,eval_X,eval_C,eval_zero]
      decide
  } }

/-- A vector is always written with its constant coefficient first. -/
def element (B : Presentation) (xs : List ℕ) : B.K :=
  BinaryCircle.VectorField.ofList B.modulus.cs B.degree (xs.map (fun n => (n:ZMod B.p)))

def noSolution : Option CurveInput :=
  input? (Presentation.linear 2) ⟨0,0,1,0,0⟩ none (some (0,0))

def binary : Option CurveInput :=
  input? (Presentation.linear 2) ⟨1,0,1,0,1⟩ (some (1,0)) (some (1,0))

def anomalous : Option CurveInput :=
  input? (Presentation.linear 5) ⟨0,0,0,3,2⟩ (some (1,1)) (some (2,4))

def power25 : Option CurveInput :=
  let v := element field25
  input? field25 ⟨0,0,0,2,v [0,1]⟩
    (some (1,v [4,2])) (some (4,v [2,4]))

def mixed30 : Option CurveInput :=
  let v := element field27
  input? field27 ⟨0,1,0,0,v [0,0,1]⟩
    (some (v [1,1,1],v [2,2,1])) (some (v [0,2,2],v [1,0,2]))

def samples : List (Option CurveInput) :=
  [some CurveInput.shortest,noSolution,binary,anomalous,power25,mixed30]

def report (D : CurveInput) : ℕ × ℕ × Answer × Option Answer :=
  (D.q,D.word.bits.length,run D,primaryOnly D)

#print axioms run_eq
#print axioms shortest_result

end ECSolve.Primary.Examples
