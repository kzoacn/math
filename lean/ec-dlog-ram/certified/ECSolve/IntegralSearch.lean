import ECSolve.IntegralSearchArithmetic

/-!
# Complete binary program for the integer ellipsoid search

The list of all suffixes of the current length is the state of the
loop. Its length is bounded by the actual visit count and each stored
entry is bounded by the original branch-height theorem. The program
also computes the visit count, which it does not take as an input.
-/

namespace ECSolve.Integral.Ellipsoid

open BinaryEC.Enumeration ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program (vectorWidth_small)

def coordinateBits (r H : ℕ) := H+1+r*((r+1)^2+H)

def layerWidth (r H V : ℕ) := vectorWidth V (vectorWidth r (coordinateBits r H+5))

def searchWidth (r H V : ℕ) := layerWidth r H V + (V+2) + 1

section Size

variable {r H k : ℕ} {E : IntData r}

theorem vectorWidth_mono {n m H : ℕ} (h : n ≤ m) : vectorWidth n H ≤ vectorWidth m H :=
  Nat.succ_le_succ (Nat.mul_le_mul_right _ h)

theorem point_bound (hb : E.SmallBranches H) (hk : k ≤ r) {x : Point k}
    (hx : x ∈ points E k) : (encode x).width ≤ vectorWidth r (coordinateBits r H+5) := by
  apply le_trans _ (vectorWidth_mono hk)
  apply fin_width
  intro j
  apply width_int_of_bound
  rw [← Int.natCast_natAbs]
  exact_mod_cast hb.1 k hk x ((point_mem E x).mp hx) j

theorem layer_bound (hb : E.SmallBranches H) (hk : k ≤ r) :
    (encode (points E k)).width ≤ layerWidth r H E.visits :=
  (width_encode_list_le _ (fun _ hx => point_bound hb hk hx)).trans
    (vectorWidth_mono (length_le E hk))

theorem search_bound (hb : E.SmallBranches H) (hk : k ≤ r) :
    (encode (points E k, count E k)).width ≤ searchWidth r H E.visits := by
  have hc := (count_le E hk).trans Nat.lt_two_pow_self.le
  exact Nat.succ_le_succ (Nat.add_le_add (layer_bound hb hk) (width_nat_of_bound hc))

end Size

variable {I : Type} {X : I → Tree} {r H V k : I → ℕ} {E : ∀ i, IntData (r i)}

theorem search_small (hs : Small X r) (hh : Small X H) (hv : Small X V) :
    Small X (fun i => searchWidth (r i) (H i) (V i)) := by
  have hc := hh.succ.add (hs.mul ((hs.succ.pow 2).add hh))
  have hl := vectorWidth_small hv (vectorWidth_small hs (hc.add (Small.const X 5)))
  exact (hl.add hv.succ.succ).succ

theorem Data.start (h : Data X E) :
    P X (fun i => (points (E i) 0, count (E i) 0)) := by
  have hzero := P.const X ([0] : List (Point 0))
  have hnil := P.const X ([] : List (Point 0))
  have ht := ((P.const X (0 : ℤ)).ile h.radius).ite hzero hnil
  exact (ht.pair (P.const X 1)).congr fun i => by rw [points, count_zero]

theorem Data.step (h : Data X E) (hv : Small X (fun i => (E i).visits))
    (hk : P X k) (hkr : ∀ i, k i < r i) (hp : P X (fun i => points (E i) (k i))) :
    P X (fun i => points (E i) (k i+1)) := by
  have hs := h.small.mono (g := k) fun i => (hkr i).le
  have ht : P X (fun i => (points (E i) (k i)).flatMap (children (E i))) := by
    refine hp.flatMap ?_
    intro J Y σ he x hm hx
    exact (h.pull he).children_program (hk.pull he) (hs.pull he) hx
      ((hv.pull he).mono fun t => branch_le _ (hkr (σ t)) (hm t))
  exact ht.congr fun _ => by rw [points]

theorem Data.run (h : Data X E) (hH : Small X H)
    (hb : ∀ i, (E i).SmallBranches (H i)) (hv : Small X (fun i => (E i).visits)) :
    P X (fun i => (points (E i) (r i), count (E i) (r i))) := by
  refine h.rank.loop h.small (fun i j => (points (E i) j, count (E i) j)) ?_ h.start ?_
  · obtain ⟨b,hb'⟩ := search_small h.small hH hv
    exact ⟨b, fun i j hj => (search_bound (hb i) hj).trans (hb' i)⟩
  · intro J Y σ he j hj hk hprev
    have hn := (h.pull he).step (hv.pull he) hk hj hprev.fst
    exact (hn.pair (hprev.snd.nadd hn.length)).congr fun _ => by simp only [count_succ]

/-- Uniform search and visit count on the same inputs. -/
theorem search_program (hr : P X r) (hs : Small X r)
    (hD : P X (fun i => (E i).D)) (hS : P X (fun i => (E i).S))
    (hU : PF₂ X (fun i => (E i).U)) (hC : PF X (fun i => (E i).C))
    (hH : Small X H) (hb : ∀ i, (E i).SmallBranches (H i))
    (hv : Small X (fun i => (E i).visits)) :
    P X (fun i => (points (E i) (r i), (E i).visits)) := by
  have h : Data X E := ⟨hr,hs,hD,hS,hU,hC⟩
  exact (h.run hH hb hv).congr fun i => by rw [count_full]

theorem points_program (hr : P X r) (hs : Small X r)
    (hD : P X (fun i => (E i).D)) (hS : P X (fun i => (E i).S))
    (hU : PF₂ X (fun i => (E i).U)) (hC : PF X (fun i => (E i).C))
    (hH : Small X H) (hb : ∀ i, (E i).SmallBranches (H i))
    (hv : Small X (fun i => (E i).visits)) :
    P X (fun i => points (E i) (r i)) :=
  (search_program (E := E) hr hs hD hS hU hC hH hb hv).fst

theorem visits_program (hr : P X r) (hs : Small X r)
    (hD : P X (fun i => (E i).D)) (hS : P X (fun i => (E i).S))
    (hU : PF₂ X (fun i => (E i).U)) (hC : PF X (fun i => (E i).C))
    (hH : Small X H) (hb : ∀ i, (E i).SmallBranches (H i))
    (hv : Small X (fun i => (E i).visits)) :
    P X (fun i => (E i).visits) :=
  (search_program (E := E) hr hs hD hS hU hC hH hb hv).snd

end ECSolve.Integral.Ellipsoid
