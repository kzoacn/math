import ECSolve.DegreeSpan
import ECSolve.Project

/-!
# A finite generating set at each degree

The coefficient vector need not be unique. The linear system only uses
existence of a vector and the degree of every vector's evaluation.
-/

noncomputable section
namespace ECSolve.Degree.System

open Finset ECSolve.Height

variable {ι K R : Type*} {k : ℕ}

section Ring
variable [CommRing K] [CommRing R] {V : Vars ι K R} {x : R}

theorem term_poly (V : Vars ι K R) (a : Term ι k) : Poly V k (term V.t V.y a) := by
  rw [term]
  split
  next ha =>
    have hp := Poly.prod (V := V) (s := a.2) (w := V.y) (fun i _ => Poly.ord i)
    refine ((Poly.param.pow _).mul hp).mono ?_
    rw [one_mul]
    exact ha
  exact Poly.zero

variable [Fintype ι]

def synth (V : Vars ι K R) (c : Term ι k → K) : R :=
  ∑ a, term V.t V.y a * V.C (c a)

theorem synth_poly (V : Vars ι K R) (c : Term ι k → K) : Poly V k (synth V c) :=
  Poly.sum fun a _ => (term_poly V a).mul_const (Poly.const (c a))

theorem Span.exists_synth (h : Span V k x) :
    ∃ c : Term ι k → K, synth V c = x := by
  classical
  induction h with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simp [synth]
  | term j S hj =>
    let a : Term ι k := (⟨j,by omega⟩,S)
    have ha : fits a := hj
    refine ⟨fun b => if b = a then 1 else 0, ?_⟩
    rw [synth, sum_eq_single_of_mem a (mem_univ _)]
    · rw [if_pos rfl, map_one, mul_one, System.term, if_pos ha]
    · intro b _ hb
      rw [if_neg hb, map_zero, mul_zero]
  | add _ _ ih ik =>
    obtain ⟨c, rfl⟩ := ih
    obtain ⟨d, rfl⟩ := ik
    exact ⟨fun a => c a + d a, by simp only [synth, map_add, mul_add, sum_add_distrib]⟩
  | scale u _ ih =>
    obtain ⟨c, rfl⟩ := ih
    refine ⟨fun a => u * c a, ?_⟩
    rw [synth, synth, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [map_mul, mul_left_comm]

theorem exists_synth (hq : Quadratic V) (h : Poly V k x) :
    ∃ c : Term ι k → K, synth V c = x :=
  (Span.of_poly hq h).exists_synth

end Ring

section Family
variable [Field K] {y₀ : ι → K} {Y : ι → Bool → PowerSeries K}
    {L N : ι → Polynomial K}

/-- Univariate coefficient polynomials act with their ordinary degree. -/
theorem acts_univariate {p : Polynomial K} (hp : p.natDegree ≤ k) :
    Acts (Project.vars y₀ Y) k (p.eval 1, fun _ => (p : PowerSeries K)) := by
  have eq : (∑ j ∈ range (k+1), (Project.vars y₀ Y).C (p.coeff j) *
      (Project.vars y₀ Y).t^j) = (p.eval 1, fun _ => (p : PowerSeries K)) := by
    refine Prod.ext ?_ (funext fun ε => ?_)
    · let f : Project.Ring ι K →+* K := RingHom.fst _ _
      change f _ = _
      rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
      exact sum_congr rfl fun j _ => by rw [map_mul, map_pow]; rfl
    · let f : Project.Ring ι K →+* PowerSeries K :=
        (Pi.evalRingHom (fun _ : ι → Bool => PowerSeries K) ε).comp (RingHom.snd _ _)
      change f _ = _
      rw [map_sum]
      have hc := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K))
        (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp))
      rw [map_sum] at hc
      refine Eq.trans ?_ hc.symm
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X]
      rfl
  rw [← eq]
  intro m y hy
  exact Acts.linear k p.coeff hy

theorem quadratic (h : Project.Valid y₀ Y L N) : Quadratic (Project.vars y₀ Y) := by
  intro i
  exact ⟨_, _, acts_univariate (h.degL i), acts_univariate (h.degN i),
    Prod.ext (h.base i) (funext fun ε => h.branch i (ε i))⟩

end Family
end ECSolve.Degree.System
