import ECSolve.JetInverse
import ECSolve.ThetaJet

/-!
# Finite theta, Jacobi and Tate sums on dense jets

The formal parameter has constant term zero. The coefficient at degree
`K` therefore uses only the displayed windows. The unit input to each
sum is inverted once for the entire window.
-/

namespace ECSolve.Jet.Cell

open PowerSeries ECIdentity ECIdentity.TateAddition ECIdentity.Boxes ECIdentity.Uniqueness

variable {L : Type*} {K n m : ℕ}

/-- Allowance for index arithmetic, selecting a case and handling registers. -/
def tick (x : Cell L K) := x.charge 24

theorem Bound.tick {x : Cell L K} (hx : x.Bound n) : x.tick.Bound (n+1) :=
  hx.charge (by have := rate_base K; omega)

variable [Field L] {x y : Cell L K} {f t : L⟦X⟧} {u : L⟦X⟧ˣ}

theorem Rep.tick (hx : x.Rep f) : x.tick.Rep f := hx

def weight (x : Cell L K) (j : ℕ) :=
  (((lit K (-1:L)).pow j).mul (x.pow (j*(j+1)/2))).tick

def thetaTerm (x y v : Cell L K) (j : ℕ) :=
  ((x.weight j).mul ((v.pow j).sub (y.pow (j+1)))).tick

def theta (x y : Cell L K) :=
  let v := y.reg.inverse
  let r := total (thetaTerm x.reg y.reg v.reg) (K+1)
  (r.charge (x.cost + y.cost + v.cost)).tick

def jacobiTerm (x : Cell L K) (j : ℕ) :=
  ((x.weight j).mul (numeral L K (2*j+1))).tick

def lambda (x : Cell L K) :=
  ((total (jacobiTerm x.reg) (K+1)).charge x.cost).tick

def tailTerm (x y v : Cell L K) (a k : ℕ) :=
  let l := (numeral L K k).mul (x.pow ((a+1)*k))
  let r := ((y.pow k).add (v.pow k)).sub (numeral L K 2)
  (l.mul r).tick

def tail (x y : Cell L K) :=
  let v := y.reg.inverse
  let r := total (fun a => (total (tailTerm x.reg y.reg v.reg a) (K+1)).tick) K
  (r.charge (x.cost + y.cost + v.cost)).tick

theorem Rep.weight (hx : x.Rep t) (j : ℕ) :
    (x.weight j).Rep (A t j) :=
  (((rep_neg_one L K).pow j).mul (hx.pow (tri j))).tick

theorem Rep.theta (hx : x.Rep t) (hy : y.Rep u.val) (ht : constantCoeff t = 0) :
    (x.theta y).Rep (thetaSeries t u) := by
  apply Rep.congr (f := th K t u)
  · rw [ThetaJet.expand]
    apply Rep.tick
    apply Rep.charge
    apply rep_total
    intro j _
    exact ((hx.reg.weight j).mul
      ((hy.reg.unit_inverse.reg.pow j).sub (hy.reg.pow (j+1)))).tick
  rw [cut_theta ht,th_map]

theorem Rep.lambda (hx : x.Rep t) (ht : constantCoeff t = 0) :
    x.lambda.Rep (lambdaSeries t) := by
  apply Rep.congr (f := jacobi K t)
  · unfold jacobi
    apply Rep.tick
    apply Rep.charge
    apply rep_total
    intro j _
    have h := rep_numeral L K (2*j+1)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
    exact ((hx.reg.weight j).mul h).tick
  rw [cut_lambda ht,jacobi_map]

theorem Rep.tail (hx : x.Rep t) (hy : y.Rep u.val) (ht : constantCoeff t = 0) :
    (x.tail y).Rep (tailSeries t u) := by
  apply Rep.congr (f := tateTail K t u)
  · unfold tateTail
    apply Rep.tick
    apply Rep.charge
    apply rep_total
    intro a _
    apply Rep.tick
    apply rep_total
    intro j _
    have h := rep_numeral L K 2
    rw [Nat.cast_ofNat] at h
    exact (((rep_numeral L K j).mul (hx.reg.pow ((a+1)*j))).mul
      (((hy.reg.pow j).add (hy.reg.unit_inverse.reg.pow j)).sub h)).tick
  rw [cut_tail ht,tateTail_map]

theorem bound_weight (x : Cell L K) {j : ℕ} (hj : j ≤ K) :
    (x.reg.weight j).Bound (6*(K+1)^2) := by
  refine ((((bound_lit K (-1:L)).pow j).mul
    ((bound_reg x).pow (j*(j+1)/2))).tick).weaken ?_
  have hl := Nat.div_le_self (j*(j+1)) 2
  have hs := Nat.mul_le_mul hj (Nat.succ_le_succ hj)
  nlinarith

theorem bound_thetaTerm (x y v : Cell L K) {j : ℕ} (hj : j ≤ K) :
    (thetaTerm x.reg y.reg v.reg j).Bound (16*(K+1)^2) := by
  refine (((bound_weight x hj).mul
    (((bound_reg v).pow j).sub ((bound_reg y).pow (j+1)))).tick).weaken ?_
  nlinarith

theorem Bound.theta (hx : x.Bound n) (hy : y.Bound m) :
    (x.theta y).Bound (n+m+32*(K+1)^3) := by
  have hi := (bound_reg y).inverse
  have hcost : x.cost + y.cost + y.reg.inverse.cost ≤
      (n+m+(1+8*(K+1))) * rate K := by
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add hx hy) hi
  have hs := bound_total (N := K+1) (fun j hj =>
    bound_thetaTerm x y y.reg.inverse (j := j) (by omega))
  refine ((hs.charge hcost).tick).weaken ?_
  nlinarith [Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_jacobiTerm (x : Cell L K) {j : ℕ} (hj : j ≤ K) :
    (jacobiTerm x.reg j).Bound (14*(K+1)^2) := by
  refine (((bound_weight x hj).mul (bound_numeral L K (2*j+1))).tick).weaken ?_
  nlinarith

theorem Bound.lambda (hx : x.Bound n) :
    x.lambda.Bound (n+32*(K+1)^3) := by
  have hs := bound_total (N := K+1) (fun j hj => bound_jacobiTerm x (j := j) (by omega))
  refine ((hs.charge hx).tick).weaken ?_
  nlinarith [Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_tailTerm (x y v : Cell L K) {a k : ℕ} (ha : a < K) (hk : k ≤ K) :
    (tailTerm x.reg y.reg v.reg a k).Bound (20*(K+1)^2) := by
  refine ((((bound_numeral L K k).mul ((bound_reg x).pow ((a+1)*k))).mul
    ((((bound_reg y).pow k).add ((bound_reg v).pow k)).sub (bound_numeral L K 2))).tick).weaken ?_
  have hs := Nat.mul_le_mul ha hk
  nlinarith

theorem Bound.tail (hx : x.Bound n) (hy : y.Bound m) :
    (x.tail y).Bound (n+m+50*(K+1)^4) := by
  have hi := (bound_reg y).inverse
  have hcost : x.cost + y.cost + y.reg.inverse.cost ≤
      (n+m+(1+8*(K+1))) * rate K := by
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add hx hy) hi
  have hs := bound_total (N := K) (fun a ha =>
    (bound_total (N := K+1) (fun j hj =>
      bound_tailTerm x y y.reg.inverse ha (k := j) (by omega))).tick)
  refine ((hs.charge hcost).tick).weaken ?_
  nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

end ECSolve.Jet.Cell
