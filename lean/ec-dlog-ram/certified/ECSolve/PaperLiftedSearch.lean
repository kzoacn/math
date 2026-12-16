import ECSolve.PaperConstruct
import ECSolve.PaperRadix
import ECSolve.PaperBranchCost
import ECSolve.PaperFiniteDecode

/-! Common two-square radix for integer lifting. The only field-dependent
restriction on the base needed here is coprimality to the characteristic.
In characteristic two, any odd base satisfies that restriction. -/
namespace ECSolve.PaperRate.LiftedSearch
open Admissible ECIdentity.Rate SizeRate TraceCRT.BinaryPT Primary ShortBox
open Real

def selector (p : ℕ) := if p = 2 then 3 else p
def parameter (p n : ℕ) := choose (selector p) (start n)

theorem selector_prime {p : ℕ} (hp : p.Prime) : (selector p).Prime := by
  unfold selector
  split
  · decide
  · exact hp

theorem square (p n : ℕ) : base (selector p) n = parameter p n ^ 2+1 := by
  have h : selector p ≠ 2 := by unfold selector; split <;> omega
  simp only [Admissible.base,parameter,ite_eq_right h]

theorem coprime {p n : ℕ} (hp : p.Prime) (hn : 1 < n) :
    ¬p ∣ base (selector p) n := by
  have h := admissible (selector_prime hp) hn
  by_cases he : p = 2
  · have ho := Nat.odd_iff.mp h.1
    subst p
    omega
  · have h' := h.2.2.2
    rw [show selector p = p by simp [selector,he]] at h' ⊢
    exact fun hd => h' (dvd_mul_of_dvd_right hd _)

theorem digit_data (p n m : ℕ) :
    ∃ A, base (selector p) n = A^2+1 ∧ Nonempty (Lifted.Level A (m+1)) :=
  ⟨parameter p n,square p n,⟨Compressed.level _ _⟩⟩

def input (D : CurveInput) : Tuned.Job where
  D := D
  d := dimension (bitSpan D.q)
  B := grouped (selector D.presentation.p) (bitSpan D.q)
  hd := tuning.dim_pos (bitSpan_gt_one _)
  hb := (admissible (selector_prime D.presentation.prime.out) (bitSpan_gt_one _)).1.pow
  cap := (PaperRate.job D).cap.trans_le
    (Nat.pow_le_pow_left (grouped_bounds (selector D.presentation.p) (bitSpan D.q)).1 _)

def answer (D : CurveInput) := Tuned.Job.run Tuned.improved (input D)

theorem correct (D : CurveInput) :
    Specification.correctPair D (answer D).1 (answer D).2 := by
  rw [answer,Tuned.improved_run_eq]
  exact Algorithm.pair_correct D

/-- Per-call accounting can use different finite branch parameters and
different work allowances for each scalar call. -/
structure Call (n s t k c : ℕ) where
  d : ℕ
  e : ℕ
  schedule : Plan ℂ (d+d) (2*ShortBox.width e)
  good : Endpoint.Scheduled schedule
  groups : Fin d → ℕ
  radius : ℕ
  outer : ℕ
  inner : ℕ
  first : ℕ
  work : ℕ
  dim : d ≤ dimension n
  exponent : e+1 ≤ Nat.clog 2 n ^ s
  count : Fintype.card (Groups groups) ≤ windows t (dimension n) n
  localCost : (outer+1)*((inner+1)*work) ≤ overhead k n
  charge : c ≤ queries schedule groups radius outer inner first * work

theorem call_le {q s t k c : ℕ} (u : Call (bitSpan q) s t k c) :
    c ≤ overhead k (bitSpan q) * windows (t+81+8*s) (dimension (bitSpan q)) (bitSpan q) := by
  have h : 2 ≤ Nat.clog 2 (bitSpan q) := by
    have hh := Nat.le_pow_clog (by decide : 1 < 2) (bitSpan q)
    by_contra! he
    have h' := hh.trans (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (bitSpan q) ≤ 1 by omega))
    unfold bitSpan at h'
    simp at h'
    omega
  exact u.charge.trans (branch_budget h u.dim u.exponent u.schedule u.good u.groups
    u.radius u.outer u.inner u.first u.count u.work u.localCost)

structure Budget (k s t : ℕ) (D : CurveInput) (z : Trace) : Prop where
  preliminary : z.preliminary ≤ overhead k (bitSpan D.q)
  batches : z.batches.length ≤ overhead k (bitSpan D.q)
  setup : ∀ b ∈ z.batches, b.setup ≤ overhead k (bitSpan D.q)*(input D).B^12
  nodes : ∀ b ∈ z.batches, b.nodes.length ≤ overhead k (bitSpan D.q)*(input D).B^2
  fixedWork : ∀ b ∈ z.batches, ∀ u ∈ b.nodes, u.fixedWork ≤ overhead k (bitSpan D.q)*(input D).B^10
  calls : ∀ b ∈ z.batches, ∀ u ∈ b.nodes, u.calls.length ≤ overhead k (bitSpan D.q)*(input D).B^4
  perCall : ∀ b ∈ z.batches, ∀ u ∈ b.nodes, ∀ c ∈ u.calls, Nonempty (Call (bitSpan D.q) s t k c)

theorem search_work {k s t : ℕ} (trace : CurveInput → Trace)
    (h : ∀ D, Budget k s t D (trace D)) :
    ∃ time : ℕ → ℕ, Specification.rate time (√12) ∧
      ∀ D, Specification.correctPair D (answer D).1 (answer D).2 ∧
        (trace D).work ≤ time D.q := by
  refine ⟨clock (k+15) (t+81+8*s),rate _ _,fun D => ⟨correct D,?_⟩⟩
  have u := h D
  apply work_le_grouped (D := D) (p := selector D.presentation.p)
  exact ⟨u.preliminary,u.batches,u.setup,u.nodes,u.fixedWork,u.calls,
    fun b hb v hv c hc => (u.perCall b hb v hv c hc).elim call_le⟩

end ECSolve.PaperRate.LiftedSearch
