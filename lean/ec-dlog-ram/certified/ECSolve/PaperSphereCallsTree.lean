import ECSolve.PaperSphereCallsHeight
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset Damping FineDigits PaperRate TraceCRT.BinaryPT
variable {l h m n d H K N e w p r : ℕ}

theorem axis_limit {a : Fin h → Damping.Axis}
    (hcard : Fintype.card (Frequency a) ≤ 2^H) (i : Fin h) : (a i).period h ≤ 2^H := by
  rw [frequency_count] at hcard
  exact (single_le_prod (f:=fun i => (a i).period h)
    (fun j _ => (a j).positive.trans_le ((a j).width_le _)) (mem_univ i)).trans hcard

def inputMass (H : ℕ) := (H+H+2)*(H*H)+H
def inputScale (H : ℕ) := H+inputMass H+H*H+12
def inputPrec (H : ℕ) := H+4+H+(inputMass H + H*(H+(H+5*inputScale H)))

variable {T : Tree m n}

theorem tree_bits (hm : m ≤ H) (hc : count n+1 ≤ H)
    (hcard : Fintype.card (Frequency (axes T e w)) ≤ 2^H) (hr : r ≤ H) :
    bits T e w+r ≤ inputMass H := by
  unfold bits inputMass
  refine Nat.add_le_add (Nat.mul_le_mul (Nat.clog_le_of_le_pow ?_)
    (Nat.mul_le_mul (by rw [count_eq] at hc; omega) hm)) hr
  have hs : widthSum T e w ≤ 2^H * 2^H := by
    refine le_trans (sum_le_card_nsmul _ _ (2^H) (fun i _ =>
      ((axes T e w i).width_le _).trans (axis_limit hcard i))) ?_
    rw [card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hc.trans Nat.lt_two_pow_self.le)
  rw [pow_add,pow_add]
  have : 1 ≤ 2^H * 2^H := by exact Nat.succ_le_of_lt (by positivity)
  omega

theorem tree_precision (hm : m ≤ H) (hc : count n+1 ≤ H)
    (hcard : Fintype.card (Frequency (axes T e w)) ≤ 2^H)
    (hr : r ≤ H) (hp : p ≤ H) (hq : coeffBits T e w ≤ H) :
    precision (count n+1) p (bits T e w+r) (coeffBits T e w) ≤ inputScale H ∧
    aggregateBits (axes T e w) p (bits T e w+r) (coeffBits T e w) ≤ inputPrec H := by
  have hb := tree_bits hm hc hcard hr
  have hs : precision (count n+1) p (bits T e w+r) (coeffBits T e w) ≤ inputScale H := by
    unfold precision inputScale
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hp hb) (Nat.mul_le_mul hc hq)) _
  refine ⟨hs,?_⟩
  unfold aggregateBits inputPrec
  apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hp _) (Nat.clog_le_of_le_pow hcard))
  apply Nat.add_le_add hb
  unfold weightBits
  refine le_trans (sum_le_card_nsmul _ _ (H+(H+5*inputScale H)) ?_) ?_
  · intro i _
    exact Nat.add_le_add (Nat.clog_le_of_le_pow (((axes T e w i).width_le _).trans
      (axis_limit hcard i))) (Nat.add_le_add hq (Nat.mul_le_mul_left 5 hs))
  rw [card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

def sqHeight (H : ℕ) := H+(H+H+2)+(inputScale H+inputScale H+(8*(H+H+1)+4))
def phHeight (H : ℕ) :=
  let k := 8*(H+H+1)+4
  H+(10*H+8)*H+1 + ((H+H+(k+k+(k+k)+1+1)*(H+H)+1)*H)+1
def sqCount (H : ℕ) := H+H+H*(H+H)

variable (S : Squares l N) (Q : Quad l) (ε D : ℚ) (M : ℕ) (b : Fin d → Bool) (F : Modes d l)
    (a c : Vec (d+d)) (x : Row l (d+d)) (z : Path l (d+d) n)
    (t : Tree (d+d) n) (I : Finset (Fin (d+d))) (e w p r : ℕ)

def treeSquares :=
  join (join S (F.squares ε D)) (rowSquares (axes t e w)
    (fullRows t e x (shiftRow a c I x) z)
    (precision (count n+1) p (bits t e w+r) (coeffBits t e w)))

def treePhase (i : Frequency (axes t e w)) :=
  (Q.add (F.phase D M b)).add (rowPhase (axes t e w) (fullRows t e x (shiftRow a c I x) z) i)

def treePrec := aggregateBits (axes t e w) p (bits t e w+r) (coeffBits t e w)

theorem treeCall_eq :
    treeCall S Q ε D M b F e w a c x z t I p r =
    signedApprox t e w p r I.card (fun i =>
      (treeSquares S ε D F a c x z t I e w p r).evaluate
        (treePhase Q D M b F a c x z t I e w i) (treePrec t e w p r)) := rfl

structure TreeLimit (S : Squares l N) (Q : Quad l) (ε D : ℚ) (M : ℕ) (F : Modes d l)
    (a c : Vec (d+d)) (x : Row l (d+d)) (z : Path l (d+d) n)
    (t : Tree (d+d) n) (e w p r H : ℕ) : Prop where
  large : 32 ≤ H
  dim : d+d ≤ H
  count_le : count n+1 ≤ H
  size : N ≤ H
  scale : e ≤ H
  mass : r ≤ H
  budget : p ≤ H
  coefficients : coeffBits t e w ≤ H
  card : Fintype.card (Frequency (axes t e w)) ≤ 2^H
  leaves : LeafSmall H t
  forms : S.Height H
  phase : Q.Height H
  epsilon : RatBound ε H
  denom : RatBound D H
  index : M ≤ 2^H
  modes : F.Height H
  endpoints : ∀ i, (a i).natAbs ≤ 2^H ∧ (c i).natAbs ≤ 2^H
  head : ∀ i, (x i).Height H
  tail : ∀ i j, ((z i).1 j).Height H ∧ ((z i).2 j).Height H

theorem tree_limits (h : TreeLimit S Q ε D M F a c x z t e w p r H)
    (i : Frequency (axes t e w)) :
    (treeSquares S ε D F a c x z t I e w p r).Height (sqHeight H) ∧
    (treePhase Q D M b F a c x z t I e w i).Height (phHeight H) ∧
    treePrec t e w p r ≤ inputPrec H ∧
    N+(d+d)+(count n+1)*((d+d)+(d+d)) ≤ sqCount H := by
  have hx (j) : (shiftRow a c I x j).Height (H+H+1) := by
    apply Aff.Height.add (h.head j)
    apply Aff.Height.const
    apply LLL.rb_neg
    apply rb_int
    split
    · exact (h.endpoints j).1
    · exact (h.endpoints j).2
  have hh := h.large
  have ht : LeafSmall (H+H+1) t := by
    have hu {m n : ℕ} (u : Tree m n) (hu : LeafSmall H u) : LeafSmall (H+H+1) u := by
      induction u with
      | point y => exact fun i => (hu i).trans (Nat.pow_le_pow_right (by decide) (by omega))
      | step _ _ _ ih => exact ih hu
    exact hu _ h.leaves
  have hR (j k) : (fullRows t e x (shiftRow a c I x) z j k).Height (8*(H+H+1)+4) := by
    cases j using Fin.cases
    · exact (pad_height h.head _ k).mono (by omega)
    next j =>
      simp only [fullRows,Fin.cons_succ]
      exact rows_height (by omega) (h.scale.trans (by omega)) ht hx (fun i j =>
        ⟨(h.tail i j).1.mono (by omega),(h.tail i j).2.mono (by omega)⟩) j k
  have hs := tree_precision h.dim h.count_le h.card h.mass h.budget h.coefficients
  have h1 := mode_squares_height h.modes h.epsilon h.denom
  have h2 := mode_phase_height h.modes h.denom h.index b
  have h3 := row_squares_height _ _ (hs.1.trans Nat.lt_two_pow_self.le)
    (fun j => (axis_limit h.card j).trans (Nat.pow_le_pow_right (by decide)
      (show H ≤ inputScale H by unfold inputScale; omega))) hR
  have h4 := row_phase_height _ _ i (axis_limit h.card) hR
  have hd := h.dim
  have hd' : d ≤ H := by omega
  have hc := h.count_le
  refine ⟨join_height (join_height h.forms h1) h3,?_,hs.2,?_⟩
  · apply ((h.phase.add h2).add h4).mono
    unfold phHeight
    dsimp only
    gcongr
  exact Nat.add_le_add (Nat.add_le_add h.size hd)
    (Nat.mul_le_mul hc (Nat.add_le_add hd hd))

theorem tree_charge {f : ℕ → ℕ} (H : Low (fun _ n => f n)) (k : ℕ) :
    ∃ v, ∀ {q l N n d : ℕ}, 1 < q → l ≤ k*ceilSqrt q →
    ∀ (S : Squares l N) (Q : Quad l) (ε D : ℚ) (M : ℕ) (b : Fin d → Bool) (F : Modes d l)
    (a c : Vec (d+d)) (x : Row l (d+d)) (z : Path l (d+d) n)
    (t : Tree (d+d) n) (I : Finset (Fin (d+d))) (e w p r : ℕ),
    TreeLimit S Q ε D M F a c x z t e w p r (f q) →
    let Y := treeSquares S ε D F a c x z t I e w p r
    (∀ j, 0 ≤ Y.weight j) →
    (Summable fun y : BinaryEC.Duplication.Lattice l => ‖decay (Y.energy (BinaryEC.Duplication.embed y))‖) →
    ∀ i, Y.charge (treePhase Q D M b F a c x z t I e w i) (treePrec t e w p r) ≤ overhead v q := by
  have C := Low.const
  have hb := (((H.add H).add (C 2)).mul (H.mul H)).add H
  have hs := (((H.add hb).add (H.mul H)).add (C 12))
  have hp : Low (fun _ n => inputPrec (f n)) := (((H.add (C 4)).add H).add (hb.add (H.mul (H.add (H.add ((C 5).mul hs))))))
  have hR := ((C 8).mul ((H.add H).add (C 1))).add (C 4)
  have hy : Low (fun _ n => sqHeight (f n)) := (H.add ((H.add H).add (C 2))).add ((hs.add hs).add hR)
  have hf := ((H.add (((C 10).mul H).add (C 8) |>.mul H)).add (C 1))
  have hQ := ((((hR.add hR).add (hR.add hR)).add (C 1)).add (C 1)).mul (H.add H)
  have hg : Low (fun _ n => phHeight (f n)) := (hf.add ((((H.add H).add hQ).add (C 1)).mul H)).add (C 1)
  have hc : Low (fun _ n => sqCount (f n)) := (H.add H).add (H.mul (H.add H))
  obtain ⟨v,hv⟩ := Squares.evaluate_low hy hg hp hc k
  refine ⟨v,?_⟩
  intro q l N n d hq hl S Q ε D M b F a c x z t I e w p r h Y hw ht i
  obtain ⟨hY,hP,hp',hc'⟩ := tree_limits S Q ε D M b F a c x z t I e w p r h i
  exact (hv 0 q hq hl hc' Y _ _ hw ht hY hP hp').2
end ECSolve.ShortBox.Window
