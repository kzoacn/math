import ECSolve.FamilyInput
import ECSolve.JetLiftCost
import ECSolve.PaperIntegration

/-! The marked deformation fixes the constant coefficient of t.
No transversality assumption is required. A zero jet is represented
by X^(M+1) times 1. Otherwise the factorization is exact, and 2M
coefficients of precision suffice to extract a unit to precision M. -/
namespace ECSolve.Uniformizer
open PowerSeries TraceRead ECIdentity.Uniqueness ECIdentity.TateAddition
variable {K ι : Type*} [Field K] {M s : ℕ} {t : K⟦X⟧}

noncomputable def tail (t : K⟦X⟧) (s : ℕ) : K⟦X⟧ := PowerSeries.mk fun i => coeff (s+i) t

theorem factor (h : ∀ i < s, coeff i t = 0) (hs : coeff s t ≠ 0) :
    ∃ V : K⟦X⟧ˣ, t = X^s * V.val ∧ ∀ i, coeff i V.val = coeff (s+i) t := by
  have hu : IsUnit (tail t s) := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff_apply]
    simpa [tail] using hs
  refine ⟨hu.unit,?_,?_⟩
  · rw [hu.unit_spec]
    ext i
    rw [coeff_X_pow_mul']
    split
    next hi => simp [tail,Nat.add_sub_of_le hi]
    next hi => exact h i (by omega)
  · simp [tail]

theorem factor_one (ht : constantCoeff t = 0) (h : coeff 1 t ≠ 0) :
    ∃ V : K⟦X⟧ˣ, t = X * V.val ∧ ∀ i, coeff i V.val = coeff (1+i) t := by
  simpa only [pow_one] using factor (s := 1) (t := t)
    (fun i hi => by rw [show i = 0 by omega,coeff_zero_eq_constantCoeff_apply,ht]) h

variable [DecidableEq K]

def detect (M : ℕ) (x : Jet.Cell K (2*M)) :=
  (List.range (M+1)).find? (fun i => decide ((x.read i).val ≠ 0))

def splitJet (M : ℕ) (x : Jet.Cell K (2*M)) : Run (ℕ × List K) :=
  let z := match detect M x.reg with
    | none => (M+1,[1])
    | some i => (i,(List.range (M+1)).map (fun j => (x.reg.read (i+j)).val))
  ⟨z,x.cost+100*(M+1)^2⟩

structure Valid (M : ℕ) (t : K⟦X⟧) (s : ℕ) (v : List K) : Prop where
  pos : 0 < s
  bound : s ≤ M+1
  size : v.length ≤ M+1
  unit : ∃ V : K⟦X⟧ˣ, Dense.decode v = trunc (M+1) V.val ∧
    cut K M t = cut K M (X^s * V.val) ∧ (s ≤ M → t = X^s * V.val)

omit [DecidableEq K] in
theorem empty_valid (h : ∀ i ≤ M, coeff i t = 0) : Valid M t (M+1) [1] := by
  refine ⟨by omega,le_rfl,by simp,1,?_,?_,by omega⟩
  · ext i
    simp [Dense.decode_singleton,Polynomial.coeff_one]
  · apply (cut_eq_iff _ _ _).mpr
    intro i hi
    rw [coeff_X_pow_mul',ite_eq_right (by omega),h i (by omega)]

theorem split_valid {x : Jet.Cell K (2*M)} (hx : x.Rep t) (ht : constantCoeff t = 0) :
    Valid M t (splitJet M x).val.1 (splitJet M x).val.2 := by
  unfold splitJet
  cases he : detect M x.reg with
  | none =>
    apply empty_valid
    intro i hi
    have hn := List.find?_eq_none.mp he i (List.mem_range.mpr (by omega))
    simpa [hx.reg.read (by omega : i ≤ 2*M)] using hn
  | some s =>
    obtain ⟨hn,j,hj,hjs,hsmall⟩ := List.find?_eq_some_iff_getElem.mp he
    simp only [List.getElem_range,List.length_range] at hjs hj hsmall
    subst j
    have hs : coeff s t ≠ 0 := by
      simpa [hx.reg.read (by omega : s ≤ 2*M)] using hn
    have hz (i : ℕ) (hi : i < s) : coeff i t = 0 := by
      simpa [hx.reg.read (by omega : i ≤ 2*M)] using hsmall i hi
    obtain ⟨V,hV,hc⟩ := factor hz hs
    have hp : 0 < s := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,coeff_zero_eq_constantCoeff_apply,ht] at hs
      contradiction
    dsimp only
    refine ⟨hp,hj.le,by simp,V,?_,congrArg _ hV,fun _ => hV⟩
    ext i
    rw [coeff_trunc]
    split
    next hi =>
      rw [Integration.coeff_at _ _ (by simpa using hi),List.getElem_map,List.getElem_range,
        hx.reg.read (by omega),hc]
    next hi => exact Dense.coeff_vanish _ _ (by simpa using hi)

variable [LinearOrder ι]

def run (M : ℕ) (o : ι) (a r s : K) (x z : ι → K) : Run (ℕ × List K) :=
  let A := Family.input o a r s x z
  splitJet M ((A.main (2*M) (z o)).get 2)

def work (M : ℕ) := 11000*(2*M+1)^4*Jet.rate (2*M)+100*(M+1)^2

theorem run_spec (T : Family.Data ι K) (ε : ι → Bool) (M : ℕ) :
    let g := run M T.o T.F.a T.F.r T.F.s T.x T.z
    Valid M ((T.path ε).main (T.seed ε)).t g.val.1 g.val.2 ∧ g.cost ≤ work M := by
  have h := (T.input_rep ε (2*M)).main_t (T.seed ε)
  constructor
  · unfold run
    dsimp only
    rw [← T.branch_anchor ε]
    exact split_valid h ((T.path ε).main (T.seed ε)).ht
  · exact Nat.add_le_add_right (Jet.Input.bound_main _ _ _ _) _

end ECSolve.Uniformizer
