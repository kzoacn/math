import ECSolve.TightDegreeBits
import ECSolve.TunedCore

/-!
# Quartic-precision implementation of the tunable algorithm

The new field-size cutoff admits every nontrivial query supported by
the original cutoff. The computed answer agrees with the reference for
every valid job, independently of the running-time proof.
-/

namespace ECSolve.Tuned

open Primary

def improved : Engine := ⟨TightDegree.tightPrefixValue, TightDegree.poolSize⟩

theorem improved_computes (F : Presentation) {B d m : ℕ} (hd : 0 < d) (hsize : m < B^d)
    (hpool : TightDegree.poolSize B d ≤ F.q) (hb : Odd B) (hm : Odd m) :
    Normalize.Computes (Normalize.decode improved.eval F B hd hsize) hsize := by
  intro C hΔ hp hq hP hQ hord
  have h := TightDegree.tightPrefixValue_correct F C B hd hsize hΔ hp hq hpool hb hm hP hQ hord
  exact ⟨h 0, fun n hn => h Chart.Input.second n (hn.trans (Nat.le_succ _))⟩

theorem improved_verified (h : Scalar.PolynomialSolver Gauss.solve) : Implements improved where
  correct := fun F _ _ _ hd hsize => improved_computes F hd hsize
  cost := TightDegree.Bits.prefixCost h
  bound := fun {_ _ _ _} hB hd hs => TightDegree.Bits.pool hB hd hs

theorem improved_odd_eq (i : Job) : Job.odd improved i = projectedAnswer i.D := by
  have hr := projected_ready i.D
  rw [Job.odd]
  split
  · next hp =>
      have h := (Nat.lt_succ_self (oddModulus i.D)).trans i.cap
      exact Normalize.inputOdd_of_search (oddInput i.D) i.hb h hr.odd hr.cast hr.base
        (improved_computes _ i.hd h hp i.hb hr.odd)
  exact Bounds.finiteScan_eq hr

theorem improved_run_eq (i : Job) : Job.run improved i = Algorithm.run i.D := by
  rw [Algorithm.run_eq, Job.run, improved_odd_eq]
  rfl

end ECSolve.Tuned
