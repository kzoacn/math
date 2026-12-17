import ECSolve.PaperUniformizerDelta
import Mathlib.Tactic.ComputeDegree

namespace ECSolve.Uniformizer
open Polynomial ECIdentity.Uniqueness ECIdentity.TateAddition
variable {K ι : Type*} [Field K] [LinearOrder ι]

theorem delta_degree (a b r u s v : K) :
    (delta (Family.lin a b) (Family.lin r u) (Family.lin s v)).natDegree ≤ 5 := by
  unfold delta Family.lin
  compute_degree!

theorem curve_delta (T : Family.Data ι K) :
    T.F.curve.Δ = delta T.F.a T.F.r T.F.s * T.F.a^2 := by
  simp only [Frame.curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,delta]
  ring

theorem nonzero (T : Family.Data ι K) (ε : ι → Bool) (hΔ : T.F.curve.Δ ≠ 0) :
    cut K 5 ((T.path ε).main (T.seed ε)).t ≠ 0 := by
  intro ht
  have h := delta_cut (T.path ε) (T.seed ε) ht
  let a := Family.lin (Chart.a₀ (T.z T.o)) T.F.a
  let r := Family.lin (Chart.r₀ (T.z T.o)) T.F.r
  let s := Family.lin (Chart.s₀ (T.z T.o)) T.F.s
  let p := delta a r s
  have he : cut K 5 (p : PowerSeries K) = 0 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    unfold p
    rw [delta_map]
    simp only [a,r,s,Polynomial.coeToPowerSeries.ringHom_apply,Family.lin_series]
    exact h
  have hp : p = 0 := by
    have hd : p.natDegree ≤ 5 := delta_degree _ _ _ _ _ _
    rw [← map_zero (cut K 5)] at he
    ext i
    by_cases hi : i ≤ 5
    · have hc := (cut_eq_iff _ _ _).mp he i (by omega)
      simpa using hc
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_zero]
  apply hΔ
  rw [curve_delta]
  have h₁ := congrArg (Polynomial.evalRingHom 1) hp
  change Polynomial.evalRingHom 1 (delta a r s) = _ at h₁
  rw [delta_map,map_zero] at h₁
  change delta (a.eval 1) (r.eval 1) (s.eval 1) = 0 at h₁
  simp only [a,r,s,Family.lin_end] at h₁
  rw [h₁,zero_mul]

end ECSolve.Uniformizer

namespace ECSolve.Uniformizer
open PowerSeries TraceRead ECIdentity.Uniqueness ECIdentity.TateAddition
variable {K ι : Type*} [Field K] [DecidableEq K] {M : ℕ} {t : K⟦X⟧}

/-- Only six candidate coefficients are needed. The fallback value
cannot occur on a path to a nonsingular destination. -/
def index (x : Jet.Cell K (M+5)) : ℕ :=
  ((List.range 6).find? (fun i => decide ((x.read i).val ≠ 0))).getD 0

theorem index_spec {x : Jet.Cell K (M+5)} (hx : x.Rep t) (ht : constantCoeff t = 0)
    (hn : cut K 5 t ≠ 0) :
    0 < index x ∧ index x ≤ 5 ∧ coeff (index x) t ≠ 0 ∧
      ∀ i < index x, coeff i t = 0 := by
  unfold index
  cases he : (List.range 6).find? (fun i => decide ((x.read i).val ≠ 0)) with
  | none =>
    exfalso
    apply hn
    rw [← map_zero (cut K 5)]
    apply (cut_eq_iff _ _ _).mpr
    intro i hi
    have h := List.find?_eq_none.mp he i (List.mem_range.mpr hi)
    simpa [hx.read (by omega : i ≤ M+5)] using h
  | some s =>
    obtain ⟨h,j,hj,hjs,hsmall⟩ := List.find?_eq_some_iff_getElem.mp he
    simp only [List.getElem_range,List.length_range] at hjs hj hsmall
    subst j
    have hs : coeff s t ≠ 0 := by simpa [hx.read (by omega : s ≤ M+5)] using h
    refine ⟨?_,by dsimp; omega,hs,fun i hi => ?_⟩
    · dsimp
      by_contra! hle
      rw [Nat.eq_zero_of_le_zero hle,coeff_zero_eq_constantCoeff_apply,ht] at hs
      contradiction
    · change i < s at hi
      simpa [hx.read (by omega : i ≤ M+5)] using hsmall i hi

def extract (x : Jet.Cell K (M+5)) : Run (ℕ × List K) :=
  let s := index x.reg
  let v := (List.range (M+1)).map (fun j => (x.reg.read (s+j)).val)
  ⟨(s,v),x.cost+100*(M+6)^2⟩

theorem extract_spec {x : Jet.Cell K (M+5)} (hx : x.Rep t) (ht : constantCoeff t = 0)
    (hn : cut K 5 t ≠ 0) :
    let r := extract x
    0 < r.val.1 ∧ r.val.1 ≤ 5 ∧ r.val.2.length = M+1 ∧
    ∃ V : K⟦X⟧ˣ, t = X^r.val.1 * V.val ∧ Dense.decode r.val.2 = trunc (M+1) V.val := by
  obtain ⟨hp,hl,hs,hz⟩ := index_spec hx.reg ht hn
  obtain ⟨V,hV,hc⟩ := factor hz hs
  unfold extract
  dsimp only
  refine ⟨hp,hl,by simp,V,hV,?_⟩
  ext i
  rw [coeff_trunc]
  split
  next hi =>
    rw [Integration.coeff_at _ _ (by simpa using hi),List.getElem_map,List.getElem_range,
      hx.reg.read (by omega),hc]
  next hi => exact Dense.coeff_vanish _ _ (by simpa using hi)

def compute (M : ℕ) (o : ι) (a r s : K) (x z : ι → K) : Run (ℕ × List K) :=
  let A := Family.input o a r s x z
  extract ((A.main (M+5) (z o)).get 2)

def computeWork (M : ℕ) := 11000*(M+6)^4*Jet.rate (M+5)+100*(M+6)^2

variable [LinearOrder ι]

theorem compute_spec (T : Family.Data ι K) (ε : ι → Bool) (M : ℕ)
    (hΔ : T.F.curve.Δ ≠ 0) :
    let r := compute M T.o T.F.a T.F.r T.F.s T.x T.z
    r.cost ≤ computeWork M ∧ 0 < r.val.1 ∧ r.val.1 ≤ 5 ∧ r.val.2.length = M+1 ∧
    ∃ V : K⟦X⟧ˣ, ((T.path ε).main (T.seed ε)).t = X^r.val.1 * V.val ∧
      Dense.decode r.val.2 = trunc (M+1) V.val := by
  have h := (T.input_rep ε (M+5)).main_t (T.seed ε)
  constructor
  · exact Nat.add_le_add_right (Jet.Input.bound_main _ _ _ _) _
  · unfold compute
    dsimp only
    rw [← T.branch_anchor ε]
    exact extract_spec h ((T.path ε).main (T.seed ε)).ht (nonzero T ε hΔ)

omit [DecidableEq K] in
theorem bounded_order (T : Family.Data ι K) (ε : ι → Bool) (hΔ : T.F.curve.Δ ≠ 0) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 5 ∧ ∃ V : K⟦X⟧ˣ,
      ((T.path ε).main (T.seed ε)).t = X^s * V.val := by
  classical
  obtain ⟨_,hp,hl,_,V,hV,_⟩ := compute_spec T ε 0 hΔ
  exact ⟨_,hp,hl,V,hV⟩

end ECSolve.Uniformizer
