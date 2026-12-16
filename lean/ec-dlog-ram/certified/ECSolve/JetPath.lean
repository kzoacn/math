import ECSolve.JetLiftCost
import ECSolve.JetParameter
import ECSolve.Lifted

/-!
# Dense marked parameters and their theta normalizations

A common block holds the three lifted series. The formulas from this
block only read registers. Its construction is charged by the caller
when requesting a final representative.
-/

namespace ECSolve.Jet

open PowerSeries ECIdentity ECIdentity.TateAddition

variable {ι L : Type*} [Field L] {K : ℕ} {z : ι → L} {o : ι}
    {A : Input ι L} {P : Chart.Path z o}

namespace Block

def lam (p : Block L K) := (p.reg 2).lambda

def gamma (p : Block L K) := (p.reg 1).mul p.lam.inverse

def home (p : Block L K) :=
  let u := p.reg 0
  let d := (Cell.lit K 1).sub u
  ((d.inverse.pow 2).mul u).add ((p.reg 2).tail u)

def target (p : Block L K) (ξ : List L) :=
  p.home.add ((p.gamma.inverse.pow 2).mul (Cell.load K ξ))

def arg (p : Block L K) (A : Input ι L) (z : ι → L) (i : ι) :=
  (p.reg 2).parameter (p.target (A.ξ i)) (z i)

def single (p : Block L K) (A : Input ι L) (z : ι → L) (i : ι) :=
  (p.reg 2).theta (p.arg A z i)

def pair [LinearOrder ι] (p : Block L K) (A : Input ι L) (z : ι → L) (i j : ι) :=
  if i < j then (p.reg 2).theta ((p.arg A z i).mul (p.arg A z j)) else Cell.lit K 1

structure Models (p : Block L K) {x : L} {b : Chart.Triple L⟦X⟧} (D : Chart.Model x b) : Prop where
  u : (p.reg 0).Rep D.U.val
  g : (p.reg 1).Rep D.g.val
  t : (p.reg 2).Rep D.t

variable {x : L} {b : Chart.Triple L⟦X⟧} {p : Block L K} {D : Chart.Model x b}
    {hs : Chart.Seeds z o}

theorem Models.lam (h : p.Models D) : p.lam.Rep D.lam.val := by
  rw [D.lam_eq]
  exact h.t.lambda D.ht

theorem Models.gamma (h : p.Models D) : p.gamma.Rep D.γ.val := by
  rw [Chart.Model.γ,Units.val_mul]
  exact h.g.mul h.lam.unit_inverse

theorem Models.home (h : p.Models D) (hx : Chart.Seed x) : p.home.Rep D.home := by
  have hd : ((Cell.lit K 1).sub (p.reg 0)).Rep (Chart.unit (1-D.U.val)).val := by
    rw [Chart.unit_ok hx.unit (by rw [map_sub,map_one,D.hu])]
    exact (Cell.rep_one L K).sub h.u
  exact ((hd.unit_inverse.pow 2).mul h.u).add (h.t.tail h.u D.ht)

theorem Models.target (h : p.Models (P.main hs)) (ha : A.Rep P K) (i : ι) :
    (p.target (A.ξ i)).Rep (P.target hs i) :=
  (h.home hs.anchor).add ((h.gamma.unit_inverse.pow 2).mul (ha.ξ i))

theorem Models.arg (h : p.Models (P.main hs)) (ha : A.Rep P K) (i : ι) :
    (p.arg A z i).Rep (P.arg hs i).val :=
  h.t.parameter (h.target ha i) (P.main hs).ht (P.arg_start hs i) (P.arg_X hs i) (hs.neg i)

theorem Models.single (h : p.Models (P.main hs)) (ha : A.Rep P K) (i : ι) :
    (p.single A z i).Rep (P.single hs i).val := by
  rw [P.single_eq]
  exact h.t.theta (h.arg ha i) (P.main hs).ht

theorem Models.pair [LinearOrder ι] (h : p.Models (P.main hs)) (ha : A.Rep P K) (i j : ι) :
    (p.pair A z i j).Rep (P.pair hs i j).val := by
  unfold Block.pair
  split
  next hij =>
    rw [P.pair_eq hs hij]
    have hu : ((p.arg A z i).mul (p.arg A z j)).Rep (P.arg hs i * P.arg hs j).val := by
      rw [Units.val_mul]
      exact (h.arg ha i).mul (h.arg ha j)
    exact h.t.theta hu (P.main hs).ht
  next hij =>
    rw [Chart.Path.pair, if_neg hij]
    exact Cell.rep_one L K

theorem bound_lam (p : Block L K) : p.lam.Bound (1+32*(K+1)^3) :=
  (p.bound_reg 2).lambda

theorem bound_gamma (p : Block L K) : p.gamma.Bound (50*(K+1)^3) := by
  refine ((p.bound_reg 1).mul p.bound_lam.inverse).weaken ?_
  nlinarith [Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_home (p : Block L K) : p.home.Bound (100*(K+1)^4) := by
  have hu := p.bound_reg 0
  have hd := (Cell.bound_lit K (1:L)).sub hu
  refine (((hd.inverse.pow 2).mul hu).add ((p.bound_reg 2).tail hu)).weaken ?_
  nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_target (p : Block L K) (ξ : List L) :
    (p.target ξ).Bound (250*(K+1)^4) := by
  refine (p.bound_home.add ((p.bound_gamma.inverse.pow 2).mul (Cell.bound_load K ξ))).weaken ?_
  nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_arg (p : Block L K) (A : Input ι L) (z : ι → L) (i : ι) :
    (p.arg A z i).Bound (400*(K+1)^5) := by
  refine ((p.bound_reg 2).parameter (p.bound_target (A.ξ i)) (z i)).weaken ?_
  nlinarith [Nat.zero_le (K^5),Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_single (p : Block L K) (A : Input ι L) (z : ι → L) (i : ι) :
    (p.single A z i).Bound (500*(K+1)^5) := by
  refine ((p.bound_reg 2).theta (p.bound_arg A z i)).weaken ?_
  nlinarith [Nat.zero_le (K^5),Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_pair [LinearOrder ι] (p : Block L K) (A : Input ι L) (z : ι → L) (i j : ι) :
    (p.pair A z i j).Bound (900*(K+1)^5) := by
  rw [pair]
  split
  · refine ((p.bound_reg 2).theta ((p.bound_arg A z i).mul (p.bound_arg A z j))).weaken ?_
    nlinarith [Nat.zero_le (K^5),Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]
  · exact (Cell.bound_lit _ _).weaken (by have : 1 ≤ (K+1)^5 := Nat.one_le_pow _ _ (by omega); omega)

end Block

theorem Input.Rep.main (h : A.Rep P K) (hs : Chart.Seeds z o) :
    (A.main K (z o)).Models (P.main hs) :=
  ⟨h.main_u hs,h.main_g hs,h.main_t hs⟩

theorem Input.bound_block (A : Input ι L) (K : ℕ) (x : L) :
    (A.main K x).Bound (11000*(K+1)^4) := by
  refine (Block.bound_stage x (A.bound_entries K) (le_refl K)).weaken ?_
  nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

end ECSolve.Jet
