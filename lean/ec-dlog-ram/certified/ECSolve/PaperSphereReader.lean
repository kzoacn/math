import ECSolve.PaperSphereChart
import ECSolve.PaperSphereSearch

namespace ECSolve.FineDigits.Sphere
open ECIdentity.Digits Primary TraceCRT.BinaryPT Normalize Normalize.Driver
open PaperRate PaperRate.LiftedSearch

variable {K : Type} [Field K] [DecidableEq K]

def scanAll (f : ℕ → K × Batch) : ℕ → K × Batch
  | 0 => (0,⟨1,[]⟩)
  | n+1 =>
    let x := f n
    let y := scanAll f n
    (if x.1 ≠ 0 then 1 else y.1,⟨3+x.2.setup+y.2.setup,x.2.nodes ++ y.2.nodes⟩)

theorem scanAll_ne (f : ℕ → K × Batch) (n : ℕ) :
    (scanAll f (n+1)).1 ≠ 0 ↔ ∃ j ≤ n, (f j).1 ≠ 0 := by
  suffices ∀ m, (scanAll f m).1 ≠ 0 ↔ ∃ j < m, (f j).1 ≠ 0 by
    simpa only [Nat.lt_succ_iff] using this (n+1)
  intro m
  induction m with
  | zero => simp [scanAll]
  | succ m ih =>
    rw [scanAll]
    dsimp only
    split
    next h => exact iff_of_true one_ne_zero ⟨m,Nat.lt_succ_self _,h⟩
    next h =>
      rw [ih]
      exact ⟨fun ⟨j,hj,ht⟩ => ⟨j,by omega,ht⟩,fun ⟨j,hj,ht⟩ =>
        ⟨j,by have : j ≠ m := fun he => h (he ▸ ht); omega,ht⟩⟩

theorem scanAll_work (f : ℕ → K × Batch) (n : ℕ) :
    (scanAll f n).2.work = 1 + ∑ j ∈ Finset.range n, (3+(f j).2.work) := by
  induction n with
  | zero => simp [scanAll,Batch.work]
  | succ n ih =>
    rw [scanAll,Finset.sum_range_succ]
    simp only [Batch.work,List.map_append,List.sum_append] at *
    omega

variable (D : CurveInput)

abbrev Eval := Chart.Input (oddInput D).K → Columns.Payload (oddInput D).K (width D) →
  ℕ → ℕ → ℕ → (oddInput D).K × Batch

def read (f : Eval D) (C : Chart.Input (oddInput D).K) (u : Fin 2 → ℤ) (lo hi : ℕ) :=
  let T := Columns.prepare C (radix D) (width_pos D) u
  scanAll (f C T lo hi) (radius (radix D) (width D)+1)

def reader (f : Eval D) : Reader D := fun C q =>
  match q with
  | .base n => read D f C 0 1 n
  | .mark n => read D f C Chart.Input.second 0 n

def Valid (f : Eval D) : Prop :=
  ∀ (C : Chart.Input (oddInput D).K) (hd : C.curve.Δ ≠ 0) (hp : Long C.P)
    (hq : 9 ≤ Fintype.card (oddInput D).K)
    (u : Fin 2 → ℤ)
    (p : Columns.RankPlan C hd hp hq (width_pos D) ((capacity' D).trans_le (capacity D).le) u)
    (T : Columns.Payload (oddInput D).K (width D)), T.Realizes p →
    ∀ lo hi J, lo ≤ 1 → hi ≤ oddModulus D + 1 → J ≤ radius (radix D) (width D) →
    (f C T lo hi J).1 = sumSet ⟨p.net.W,p.net.C,T.c⟩ (digits _ _ _ (capacity' D))
      (forms (radix D) (width_pos D) T.h) (shell (radix D) (width D) lo hi J)

theorem valid_replies (f : Eval D) (ok : Valid D f) :
    Responds (radix D) (width D) (prefixes (reader D f)) (capacity' D) := by
  intro C hd hp hq hP hQ hord
  have hy : 1 < (input D).B := by
    by_contra! ht
    have hu := Nat.pow_le_pow_left ht (input D).d
    rw [one_pow] at hu
    have h : oddModulus D + 1 < (input D).B ^ (input D).d := (input D).cap
    omega
  have response (u : Fin 2 → ℤ) (lo hi : ℕ) (hl : lo ≤ 1) (hh : hi ≤ oddModulus D+1) :
      (read D f C u lo hi).1 ≠ 0 ↔ ∃ J ≤ radius (radix D) (width D),
        total (C.weights hq _ _ _ (capacity' D) u) (radix D) (width D) lo hi J ≠ 0 := by
    obtain ⟨p,H,h⟩ := chart C hd hp hq (width_pos D) hy (input D).hb (capacity D).le
      (capacity' D) (projected_ready D).odd hP hQ hord u
    rw [read,scanAll_ne]
    apply exists_congr
    intro J
    exact and_congr_right fun hj => by rw [ok C hd hp hq u p _ H lo hi J hl hh hj,h]
  exact ⟨fun n hn => response 0 1 _ le_rfl (by omega),
    fun n hn => response Chart.Input.second 0 _ (by decide) (by omega)⟩

theorem solver (f : Eval D) (ok : room D → Valid D f) :
    let z := LiftedSearch.run D (reader D f)
    Specification.correctPair D z.1.1 z.1.2 ∧
    z.2.length ≤ overhead 4 (bitSpan D.q) ∧
    ∀ b ∈ z.2, ∃ C q, Within (oddModulus D) q ∧ b = (reader D f C q).2 :=
  run_spec D _ (fun h => valid_replies D f (ok h))

end ECSolve.FineDigits.Sphere
