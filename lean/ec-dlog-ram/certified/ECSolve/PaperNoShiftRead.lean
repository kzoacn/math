import ECSolve.PaperNoShift

namespace ECSolve.NoShift
open Polynomial Finset TraceRead Expand.Dense
variable {F : Type*} [Field F] [DecidableEq F] {N D K : ℕ} {ξ : F} {P Q : F[X]}

def read (ξ : F) (N L : ℕ) (xs : Array (F × F)) (pr : F × F → F) :=
  tabulate (fun i => Geometric.read ξ N i
    (fun j => ⟨pr (xs[j]?.getD (0,0)),5⟩)) (List.range (L+1))

def atIndex (xs : List F) : ℕ → F :=
  let a := xs.toArray
  fun i => a[i]?.getD 0

omit [DecidableEq F] in
theorem read_eq {L : ℕ} (hξ : ξ ≠ 0) (hs : Geometric.Separated ξ N) (hl : L < N)
    (xs : Array (F × F)) (pr : F × F → F)
    (hp : P.natDegree < N)
    (hx : ∀ j < N, pr (xs[j]?.getD (0,0)) = P.eval (Geometric.node ξ j)) :
    ∀ i ≤ L, atIndex (read ξ N L xs pr).val i = P.coeff i := by
  intro i hi
  have hi' : i < L+1 := by omega
  simp [atIndex,read,tabulate_val,List.getElem?_range hi']
  exact Geometric.read_correct ξ hs hξ (hi.trans_lt hl) P
    (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hp)) _ hx

def readWork (N L : ℕ) := 2+(L+1)*(65*N+15+6)

omit [DecidableEq F] in
theorem read_cost {L : ℕ} (hl : L < N) (xs : Array (F × F)) (pr : F × F → F) :
    (read ξ N L xs pr).cost ≤ readWork N L := by
  unfold read readWork
  have h := tabulate_cost (fun i => Geometric.read ξ N i
    (fun j => ⟨pr (xs[j]?.getD (0,0)),5⟩)) (List.range (L+1)) (C := 65*N+15) (by
      intro i hi
      rw [List.mem_range] at hi
      have hh := Geometric.read_cost ξ (by omega : i < N)
        (fun j => ⟨pr (xs[j]?.getD (0,0)),5⟩)
      simp only [sum_const,card_range,smul_eq_mul] at hh
      omega)
  rwa [List.length_range] at h

/-- Two coefficient arrays, followed by a triangular solve. The last
term covers the first-index scan, array conversion, and the quadratic
recurrence on prefix coefficients (constant-time indexed access). -/
def recover (ξ : F) (N D K : ℕ) (sample : ℕ → Run (F × F)) : Run (List F) :=
  let a := tabulate sample (List.range N)
  let xs := a.val.toArray
  let q := read ξ N (D+K) xs Prod.fst
  let f := read ξ N (D+K) xs Prod.snd
  let b := atIndex q.val
  ⟨divide b (atIndex f.val) (first b D) (K+1),
    a.cost+8*N+q.cost+f.cost+40*(D+K+2)^2⟩

def work (N D K C : ℕ) :=
  2+N*(C+6)+8*N+readWork N (D+K)+readWork N (D+K)+40*(D+K+2)^2

theorem recover_cost (hl : D+K < N) (sample : ℕ → Run (F × F))
    {C : ℕ} (hc : ∀ j < N, (sample j).cost ≤ C) :
    (recover ξ N D K sample).cost ≤ work N D K C := by
  have h := tabulate_cost sample (List.range N) (fun j hj => hc j (List.mem_range.mp hj))
  rw [List.length_range] at h
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right h _) (read_cost hl _ _)) (read_cost hl _ _)) _

theorem recover_eq (hξ : ξ ≠ 0) (hs : Geometric.Separated ξ N) (hl : D+K < N)
    (hQ : Q ≠ 0) (hD : Q.natDegree ≤ D) (hp : P.natDegree+D < N)
    (sample : ℕ → Run (F × F)) (ht : ∀ j < N,
      (sample j).val = (Q.eval (Geometric.node ξ j),(P*Q).eval (Geometric.node ξ j))) :
    (recover ξ N D K sample).val = (List.range (K+1)).map P.coeff := by
  let xs := (tabulate sample (List.range N)).val.toArray
  have hx (j : ℕ) (hj : j < N) : xs[j]?.getD (0,0) = (sample j).val := by
    simp [xs,tabulate_val,List.getElem?_range hj]
  have hq := read_eq hξ hs hl xs Prod.fst (P := Q) (by omega)
    (fun j hj => by rw [hx j hj,ht j hj])
  have hprod := natDegree_mul_le (p := P) (q := Q)
  have hf := read_eq hξ hs hl xs Prod.snd (P := P*Q) (by omega)
    (fun j hj => by rw [hx j hj,ht j hj])
  unfold recover
  dsimp only
  rw [first_eq hQ hD (fun i hi => hq i (by omega))]
  exact divide_eq hQ hD hq hf

end ECSolve.NoShift
