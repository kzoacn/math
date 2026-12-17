import ECSolve.JetLift
import ECSolve.JetInput

/-!
# Cost and specialization of the common lift

The three prescribed series are built directly from the dense path.
The stage counter grows linearly in the number of corrections. Each
correction uses bounded theta windows and three scalar solves.
-/

namespace ECSolve.Jet

open PowerSeries

variable {ι L : Type*} [Field L] {K n : ℕ}

namespace Block

variable {b : Chart.Triple (Cell L K)} {p : Block L K}

omit [Field L] in
theorem Bound.weaken {m : ℕ} (hp : p.Bound n) (h : n ≤ m) : p.Bound m :=
  Nat.le_trans hp (Nat.mul_le_mul_right _ h)

theorem bound_start (K : ℕ) (x : L) : (start K x).Bound 4 := by
  exact bound_pack (a := 0) (b := 1) (fun i => Cell.bound_lit K (![x,1,0] i)) (Nat.zero_le _)

theorem bound_residual (p : Block L K) {B : Cell L K} (hb : B.Bound 20)
    {j : ℕ} (hj : j ≤ 4) :
    (residual B j p).Bound (800*(K+1)^3) := by
  have hu := bound_reg p 0
  have hg := bound_reg p 1
  have ht := bound_reg p 2
  have ha : j^2 ≤ 16 := Nat.pow_le_pow_left hj 2
  have hq : j*(j-1)/2 ≤ 8 :=
    Nat.div_le_div_right (Nat.mul_le_mul hj (show j-1 ≤ 4 by omega))
  have hv := (hu.pow j).weaken (show 1+j*(1+1) ≤ 9 by omega)
  have hw := hg.pow (j^2-1)
  have hl := (hw.mul (hu.pow (j*(j-1)/2))).mul (ht.theta hv)
  have hr := hb.mul ((ht.theta hu).pow (j^2))
  have hm := Nat.mul_le_mul_right (1+1+32*(K+1)^3+1) ha
  have hs : 1 ≤ (K+1)^3 := Nat.one_le_pow _ _ (by omega)
  exact ((hl.sub hr).tick).weaken (by omega)

theorem bound_row (hb : ∀ i, (b i).Bound 20) (p : Block L K)
    {k : ℕ} (hk : k ≤ K) : (row b p k).cost ≤ (3*(800*(K+1)^3+1)+1)*rate K := by
  have hr := (bound_residual p (hb 0) (by decide : 2 ≤ 4)).read hk
  have hs := (bound_residual p (hb 1) (by decide : 3 ≤ 4)).read hk
  have ht := (bound_residual p (hb 2) (by decide : 4 ≤ 4)).read hk
  have := rate_base K
  simp only [row]
  rw [Nat.add_mul,Nat.mul_assoc,one_mul]
  omega

theorem bound_correct (x : L) (p : Block L K) {k : ℕ}
    (hk : k ≤ K) (v : Chart.Triple L) (i : Fin 3) :
    (correct x p k v i).Bound (1700+2*K) := by
  have hs : (Scalar.solve x v i).cost ≤ 1600*rate K :=
    Nat.le_trans (Scalar.cost_solve _ _ _) (Nat.mul_le_mul_left 1600 (rate_base K))
  exact ((((bound_reg p i).add
    (Cell.bound_monomial K k (Scalar.solve x v i).val)).charge hs).tick).weaken (by omega)

theorem Bound.advance {c : ℕ} (hp : p.Bound c) (x : L)
    (hb : ∀ i, (b i).Bound 20) (hn : n+1 ≤ K) :
    (p.advance x b n).Bound (c+10000*(K+1)^3) := by
  have hu : p.cost + (row b p (n+1)).cost ≤
      (c+(3*(800*(K+1)^3+1)+1))*rate K := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hp (bound_row hb p hn)
  refine (bound_pack (bound_correct x p hn (row b p (n+1)).val) hu).weaken ?_
  nlinarith [Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_stage (x : L) (hb : ∀ i, (b i).Bound 20) (hn : n ≤ K) :
    (stage x b n).Bound (4+n*(10000*(K+1)^3)) := by
  induction n with
  | zero => simpa only [stage,Nat.zero_mul,Nat.add_zero] using bound_start K x
  | succ n ih =>
    rw [stage,Nat.succ_mul,← Nat.add_assoc]
    exact (ih (by omega)).advance x hb hn

end Block

namespace Input

variable {A : Input ι L} {z : ι → L} {o : ι} {P : Chart.Path z o}

def entries (A : Input ι L) (K : ℕ) (i : Fin 3) :=
  let a := Cell.load K A.a
  let r := Cell.load K A.r
  let s := Cell.load K A.s
  ![a, s.mul (a.pow 2), (a.pow 4).mul ((r.mul s).sub a)] i

def main (A : Input ι L) (K : ℕ) (x : L) := Block.stage x (A.entries K) K

theorem Rep.entries (h : A.Rep P K) (i : Fin 3) :
    (A.entries K i).Rep (Chart.entries P.a P.r P.s i) := by
  fin_cases i
  · exact h.a
  · exact h.s.mul (h.a.pow 2)
  · exact (h.a.pow 4).mul ((h.r.mul h.s).sub h.a)

theorem bound_entries (A : Input ι L) (K : ℕ) (i : Fin 3) :
    (A.entries K i).Bound 20 := by
  have ha := Cell.bound_load K A.a
  have hr := Cell.bound_load K A.r
  have hs := Cell.bound_load K A.s
  fin_cases i
  · exact ha.weaken (by decide)
  · exact (hs.mul (ha.pow 2)).weaken (by decide)
  · exact ((ha.pow 4).mul ((hr.mul hs).sub ha)).weaken (by decide)

theorem bound_main (A : Input ι L) (K : ℕ) (x : L) (i : Fin 3) :
    ((A.main K x).get i).Bound (11000*(K+1)^4) := by
  refine ((Block.bound_stage x (A.bound_entries K) (le_refl K)).get i).weaken ?_
  nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem Rep.main_u (h : A.Rep P K) (hs : Chart.Seeds z o) :
    ((A.main K (z o)).get 0).Rep (P.main hs).U.val := by
  let S := Chart.system hs.anchor _ (P.entries_start hs.anchor)
  have hu : constantCoeff (S.solution 0) = z o := S.starts 0
  change Cell.Rep _ (Chart.unit (S.solution 0)).val
  rw [Chart.unit_ok hs.anchor.live hu]
  exact Block.rep_solution hs.anchor (P.entries_start hs.anchor) h.entries 0

theorem Rep.main_g (h : A.Rep P K) (hs : Chart.Seeds z o) :
    ((A.main K (z o)).get 1).Rep (P.main hs).g.val := by
  let S := Chart.system hs.anchor _ (P.entries_start hs.anchor)
  have hg : constantCoeff (S.solution 1) = 1 := S.starts 1
  change Cell.Rep _ (Chart.unit (S.solution 1)).val
  rw [Chart.unit_ok one_ne_zero hg]
  exact Block.rep_solution hs.anchor (P.entries_start hs.anchor) h.entries 1

theorem Rep.main_t (h : A.Rep P K) (hs : Chart.Seeds z o) :
    ((A.main K (z o)).get 2).Rep (P.main hs).t :=
  Block.rep_solution hs.anchor (P.entries_start hs.anchor) h.entries 2

end Input
end ECSolve.Jet
