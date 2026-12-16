import ECSolve.ColumnsPrefix
import ECSolve.RankTwo

/-!
# Digit plans for the two rank-two searches

The same plan for a fixed starting offset evaluates every prefix used by
the corresponding search. Both the zero offset and the second axis are
covered, even when a multiple along the orbit is a relation.
-/

noncomputable section
namespace ECSolve.Columns
open ECIdentity ECIdentity.Digits Finset

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    {B d m : ℕ} (C : Chart.Input K)
    (hΔ : C.curve.Δ ≠ 0) (hp : Long C.P) (hq : 9 ≤ Fintype.card K)
    (hd : 0 < d) (hsize : m < B^d)

abbrev RankPlan (u : Fin 2 → ℤ) :=
  Plan (C.frame (Chart.Input.chosen_ok hq)) (C.π (Chart.Input.chosen_ok hq) hΔ hp)
    u hd (digits B d m hsize)

theorem rank_pre (u : Fin 2 → ℤ) (p : RankPlan C hΔ hp hq hd hsize u)
    (hB : Odd B) (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (N : ℕ) (hN : N ≤ m+1) :
    p.pre N = ∑ i ∈ range N, C.weights hq B d m hsize u i :=
  p.pre_scan (C.regular _ hΔ) (C.spans _) hp hB hm hP (C.killed _ hΔ hp hP hQ u)
    (hN.trans_lt (next_lt hB hm hsize))

theorem rank_prefix (hd : 0 < d) (hB : Odd B) (hsize : m < B^d)
    (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (hord : 12*d+6 < addOrderOf C.P) (u : Fin 2 → ℤ) :
    ∃ p : RankPlan C hΔ hp hq hd hsize u,
      ∀ N ≤ m+1, p.pre N = ∑ i ∈ range N, C.weights hq B d m hsize u i := by
  let h := Chart.Input.chosen_ok hq
  have he : C.π h hΔ hp (C.frame h).e = C.P := C.first_eq h hΔ hp
  obtain ⟨p⟩ := has_plan (C.frame h) (C.π h hΔ hp)
    ((C.frame h).kernel (C.regular _ hΔ) (C.spans _) hp)
    u hd (digits B d m hsize) (by rw [he]; exact hord)
  exact ⟨p, rank_pre C hΔ hp hq hd hsize u p hB hm hP hQ⟩

theorem rank_derivative (u : Fin 2 → ℤ) (p : RankPlan C hΔ hp hq hd hsize u)
    (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0) (i : Col d) :
    let F := C.frame (Chart.Input.chosen_ok hq)
    2 * F.y (p.t i) + C.r * F.x (p.t i) + C.a ≠ 0 :=
  p.derivative ((C.frame _).kernel (C.regular _ hΔ) (C.spans _) hp) hm
    (C.killed _ hΔ hp hP hQ _) (C.killed _ hΔ hp hP hQ _) i

end ECSolve.Columns
