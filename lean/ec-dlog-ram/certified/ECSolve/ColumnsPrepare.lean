import ECSolve.ColumnsPayload
import ECSolve.ColumnsRankTwo
import ECSolve.Pointwise

/-!
# Preparing a digit prefix from the curve input

The program supplies the five chart elements to the integer-index
ladder. It computes the shifted columns, coordinates and external
units without using point group operations or an order oracle.
-/

namespace ECSolve.Columns
open ECIdentity ECIdentity.Digits Finset

variable {K : Type*} [Field K] [DecidableEq K] {B d m : ℕ} (C : Chart.Input K)

def prepare (B : ℕ) (hd : 0 < d) (u : Fin 2 → ℤ) :=
  build C.evalW Chart.Input.first C.a B hd u

variable [Fintype K] (hΔ : C.curve.Δ ≠ 0) (hp : Long C.P) (hq : 9 ≤ Fintype.card K)
  (hd : 0 < d) (hsize : m < B^d)

theorem prepare_correct (hord : 12*d+6 < addOrderOf C.P) (u : Fin 2 → ℤ) :
    ∃ p : RankPlan C hΔ hp hq hd hsize u, (prepare C B hd u).Realizes p := by
  let h := Chart.Input.chosen_ok hq
  have he : C.π h hΔ hp (C.frame h).e = C.P := C.first_eq h hΔ hp
  rw [prepare, C.evalW_eq h]
  exact build_correct (C.frame h) (C.π h hΔ hp)
    ((C.frame h).kernel (C.regular h hΔ) (C.spans h) hp)
    hd (digits B d m hsize) (by rw [he]; exact hord) u

theorem prepared_prefix (hd : 0 < d) (hB : Odd B) (hsize : m < B^d)
    (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (hord : 12*d+6 < addOrderOf C.P) (u : Fin 2 → ℤ) :
    ∃ p : RankPlan C hΔ hp hq hd hsize u, (prepare C B hd u).Realizes p ∧
      ∀ N ≤ m+1, p.pre N = ∑ i ∈ range N, C.weights hq B d m hsize u i := by
  obtain ⟨p,he⟩ := prepare_correct C hΔ hp hq hd hsize hord u
  exact ⟨p,he,rank_pre C hΔ hp hq hd hsize u p hB hm hP hQ⟩

theorem prepared_list (hd : 0 < d) (hB : Odd B) (hsize : m < B^d)
    (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (hord : 12*d+6 < addOrderOf C.P) (u : Fin 2 → ℤ) :
    let D := prepare C B hd u
    ∃ p : RankPlan C hΔ hp hq hd hsize u, D.Realizes p ∧
      ∀ N (hN : N ≤ m+1),
        ∑ i ∈ range N, C.weights hq B d m hsize u i =
          Edge.prefixList ⟨p.net.W, p.net.C, D.c⟩ (digits B d m hsize) (D.v B hd) 0
            (digits B d N (hN.trans_lt (next_lt hB hm hsize))) := by
  obtain ⟨p,he,hs⟩ := prepared_prefix C hΔ hp hq hd hB hsize hm hP hQ hord u
  refine ⟨p,he,fun N hN => ?_⟩
  rw [← hs N hN, p.pre_eq (hN.trans_lt (next_lt hB hm hsize)), he.c_eq, he.v_eq]
  rfl

end ECSolve.Columns
