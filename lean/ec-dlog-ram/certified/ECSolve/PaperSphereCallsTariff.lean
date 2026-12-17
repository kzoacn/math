import ECSolve.PaperSphereCallsNode
import ECSolve.PaperSphereArithmeticSize
import ECSolve.PaperSphereArithmeticRoot
import ECSolve.PaperSphereLiftLevels

/-! Rational RAM work around the Gaussian solver. The finite index sets are
enumerated by mixed radix counters and masks. The dyadic choice count used
for precision is computed by a product, independently of that enumeration. -/
namespace ECSolve.ShortBox.Window
open FineDigits SphereGrid Teich.RAM Finset Damping Lifted PaperRate TraceCRT.BinaryPT
variable {l m d n e w p r u v : ℕ}

/-- At every depth the chosen radix is bounded by the initial dyadic
radius times a fixed constant. Charge even a fresh level construction for
each coefficient read. -/
theorem packed_level_le (h : 32 ≤ w) (he : e ≤ w) (hr : 2^w ≤ u) (hm : m ≤ u) :
    (packedLevel (radix e) m).cost ≤ levelWork u u ∧ advance e ≤ w := by
  have hs : rootExp e ≤ w := by unfold rootExp; omega
  exact ⟨(packedLevel_cost _ _).trans
    (levelWork_mono ((Nat.pow_le_pow_right (by decide) hs).trans hr) hm),
    by unfold advance rootExp; omega⟩

/-- Per completed branch and frequency, the first term allows construction
of dense affine rows and quadratic products, traversal of the nested mask
and terminal point prefixes, and accumulation of signed pairs. The second
allows both Lagrange rows in collect, recomputed for each summand. The
last allows a complete coefficient scan and a fresh level computation at
each index for both coeffBits and the Fourier weights. -/
def tariff (u : ℕ) :=
  65536*(u+2)^12 + 256*(u+2)^3 +
    (u+1)*(u+1)*(twistWork u + 2*levelWork u u + 256)

theorem tariff_mono (h : u ≤ v) : tariff u ≤ tariff v := by
  have ht : twistWork u ≤ twistWork v := by
    unfold twistWork atomWork
    dsimp only
    gcongr
  have hl := levelWork_mono h h
  unfold tariff
  gcongr

theorem tariff_low {z : ℕ → ℕ → ℕ} (h : Low z) :
    Low (fun p q => tariff (z p q)) := by
  have c := Low.const
  have x := ((c 2).mul h).add (c 2)
  have f := (c 5).mul h
  have ha := ((((h.add (((c 2).add h).mul x)).add h).add f).add f).add (c 2)
  have tw : Low (fun p q => twistWork (z p q)) :=
    ((c 4).mul ((c 65536).mul ((ha.add (c 40)).pow 3))).add (c 128)
  have hu := (SphereCRT.low_cutoff h h).add (c 1)
  have hw := (c 4096).mul (hu.pow 5)
  have hs := (((c 2).mul (((h.pow 2).add (c 1)).mul hu)).add (c 2)).mul hw
  have hl : Low (fun p q => levelWork (z p q) (z p q)) := (c 4).add ((h.add (c 1)).mul hs)
  have y := h.add (c 2)
  exact (((c 65536).mul (y.pow 12)).add ((c 256).mul (y.pow 3))).add
    (((h.add (c 1)).mul (h.add (c 1))).mul ((tw.add ((c 2).mul hl)).add (c 256)))

/-- Cardinality bounds each individual period since all periods are positive. -/
theorem period_le_card (a : Fin n → Axis) (i : Fin n) :
    (a i).period n ≤ Fintype.card (Frequency a) := by
  rw [frequency_count]
  exact single_le_prod (f:=fun i => (a i).period n)
    (fun j _ => (a j).positive.trans_le ((a j).width_le _)) (mem_univ i)

def load (l N : ℕ) (T : Tree m n) (e w p r : ℕ) :=
  l+N+m+(count n+1)+2^(e+32)+p+r+coeffBits T e w+
    Fintype.card (Frequency (axes T e w))+
    precision (count n+1) p (bits T e w+r) (coeffBits T e w)+aggregateBits (axes T e w) p (bits T e w+r) (coeffBits T e w)

theorem twists_le {a : Fin n → Axis} {s b k : ℕ}
    (hn : n ≤ u) (hs : s ≤ u) (hb : b ≤ u) (hk : k ≤ u)
    (hw : weightBits a s b ≤ u) (hcard : Fintype.card (Frequency a) ≤ u) :
    (∑ i, (a i).period n * (4*atomWork (guardBits a s b k+b+5*s+5*s+2)+128)) ≤
      (u+1)*(u+1)*twistWork u := by
  have ht : 4*atomWork (guardBits a s b k+b+5*s+5*s+2)+128 ≤ twistWork u := by
    unfold twistWork atomWork guardBits
    dsimp only
    gcongr
    omega
  refine le_trans (sum_le_card_nsmul _ _ (Fintype.card (Frequency a)*twistWork u)
    (fun i _ => Nat.mul_le_mul (period_le_card a i) ht)) ?_
  rw [card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hn.trans (Nat.le_succ _)) (hcard.trans (Nat.le_succ _)))

theorem tree_twists (T : Tree m n) (l N e w p r : ℕ) :
    let a := axes T e w
    let b := coeffBits T e w
    let s := precision (count n+1) p (bits T e w+r) b
    let k := aggregateBits a p (bits T e w+r) b
    let u := load l N T e w p r
    (∑ i, (a i).period (count n+1) * (4*atomWork (guardBits a s b k+b+5*s+5*s+2)+128)) ≤
      (u+1)*(u+1)*twistWork u := by
  intro a b s k u
  have hu : count n+1 ≤ u ∧ s ≤ u ∧ b ≤ u ∧ k ≤ u ∧ Fintype.card (Frequency a) ≤ u := by
    dsimp only [u,load,a,b,k,s]
    generalize 2^(e+32) = y
    omega
  have hh : weightBits a s b ≤ k := by unfold k aggregateBits s; omega
  exact twists_le hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 (hh.trans hu.2.2.2.1) hu.2.2.2.2

theorem level_in_load (T : Tree m n) (l N e w p r : ℕ)
    {j : ℕ} (hj : j ≤ e+32) :
    (packedLevel (radix j) m).cost ≤ levelWork (load l N T e w p r) (load l N T e w p r) ∧
    advance j ≤ e+32 :=
  packed_level_le (by omega) hj (by unfold load; omega) (by unfold load; generalize 2^(e+32) = y; omega)

end ECSolve.ShortBox.Window
