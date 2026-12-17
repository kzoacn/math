import ECSolve.JetTheta
import ECSolve.JetJacobian

/-!
# Three dense coefficient recursions at a marked node

The program keeps one concrete triple of finite lists. Each step first
computes the three residual coefficients, then solves for corrections,
then writes the next triple. The row and the previous triple are shared.
The proof identifies every step with the corresponding formal stage.
-/

namespace ECSolve.Jet

open PowerSeries Chart ECIdentity.TateAddition

variable {L : Type*} {K n : ℕ}

/-- Three materialized cells with a common previously charged cost. -/
structure Block (L : Type*) (K : ℕ) where
  fst : Cell L K
  snd : Cell L K
  trd : Cell L K
  prior : ℕ

namespace Block

def pack (d : Triple (Cell L K)) (c : ℕ) : Block L K := ⟨d 0,d 1,d 2,c⟩

def cost (p : Block L K) := p.prior + p.fst.cost + p.snd.cost + p.trd.cost + 32

def reg (p : Block L K) (i : Fin 3) := (![p.fst,p.snd,p.trd] i).reg

def get (p : Block L K) (i : Fin 3) := (p.reg i).charge p.cost

def Bound (p : Block L K) (b : ℕ) := p.cost ≤ b * rate K

theorem reg_pack (d : Triple (Cell L K)) (c : ℕ) (i : Fin 3) :
    (pack d c).reg i = (d i).reg := by
  fin_cases i <;> rfl

theorem bound_reg (p : Block L K) (i : Fin 3) : (p.reg i).Bound 1 :=
  Cell.bound_reg _

theorem Bound.get {p : Block L K} {b : ℕ} (h : p.Bound b) (i : Fin 3) :
    (p.get i).Bound (1+b) :=
  (bound_reg p i).charge h

theorem bound_pack {d : Triple (Cell L K)} {b c a : ℕ}
    (hd : ∀ i, (d i).Bound b) (hc : c ≤ a * rate K) :
    (pack d c).Bound (a+b+b+b+1) := by
  unfold Bound cost pack
  simp only [Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc (hd 0))
    (hd 1)) (hd 2)) ((by decide : 32 ≤ 100).trans (rate_base K))

variable [Field L]

def start (K : ℕ) (x : L) :=
  pack (fun i => Cell.lit K (![x,1,0] i)) 0

def residual (b : Cell L K) (j : ℕ) (p : Block L K) :=
  let u := p.reg 0
  let g := p.reg 1
  let t := p.reg 2
  let left := ((g.pow (j^2-1)).mul (u.pow (j*(j-1)/2))).mul (t.theta (u.pow j))
  let right := b.mul ((t.theta u).pow (j^2))
  (left.sub right).tick

def row (b : Triple (Cell L K)) (p : Block L K) (k : ℕ) :
    TraceRead.Run (Triple L) :=
  let r := (residual (b 0) 2 p).read k
  let s := (residual (b 1) 3 p).read k
  let t := (residual (b 2) 4 p).read k
  ⟨![-r.val,-s.val,-t.val],r.cost + s.cost + t.cost + 32⟩

def correct (x : L) (p : Block L K) (k : ℕ) (v : Triple L) (i : Fin 3) :=
  let d := Scalar.solve x v i
  (((p.reg i).add (Cell.monomial K k d.val)).charge d.cost).tick

def advance (x : L) (b : Triple (Cell L K)) (p : Block L K) (n : ℕ) :=
  let r := row b p (n+1)
  pack (correct x p (n+1) r.val) (p.cost + r.cost)

def stage (x : L) (b : Triple (Cell L K)) : ℕ → Block L K
  | 0 => start K x
  | n+1 => advance x b (stage x b n) n

variable {x : L} {b : Triple (Cell L K)} {p : Block L K}
  {β q : Triple L⟦X⟧}

def Rep (p : Block L K) (q : Triple L⟦X⟧) := ∀ i, (p.reg i).Rep (q i)

theorem rep_start (K : ℕ) (x : L) :
    (start K x).Rep (fun i => C (origin x i)) := by
  intro i
  rw [start,reg_pack]
  exact (Cell.rep_lit K (origin x i)).reg

theorem Rep.residual (hp : p.Rep q) (hx : Seed x) (hq : Lift.Start (origin x) q)
    {B : Cell L K} {D : L⟦X⟧} (hb : B.Rep D) (j : ℕ) :
    (p.residual B j).Rep (Chart.error D j q) := by
  have hu : constantCoeff (q 0) = x := hq 0
  have ht : constantCoeff (q 2) = 0 := hq 2
  have h₁ : (p.reg 0).Rep (Chart.unit (q 0)).val := by
    rw [unit_ok hx.live hu]
    exact hp 0
  have h₂ : ((p.reg 0).pow j).Rep (Chart.unit (q 0)^j).val := by
    rw [Units.val_pow_eq_pow_val]
    exact h₁.pow j
  exact (((((hp 1).pow (j^2-1)).mul ((hp 0).pow (choose j))).mul
    ((hp 2).theta h₂ ht)).sub (hb.mul (((hp 2).theta h₁ ht).pow (j^2)))).tick

theorem row_val (b : Triple (Cell L K)) (p : Block L K) (k : ℕ) (i : Fin 3) :
    (row b p k).val i = -((residual (b i) (i.val+2) p).read k).val := by
  fin_cases i <;> rfl

theorem Rep.row (hp : p.Rep q) (hx : Seed x) (hq : Lift.Start (origin x) q)
    (hb : ∀ i : Fin 3, constantCoeff (β i) = initial x (i.val+2))
    (hc : ∀ i, (b i).Rep (β i)) {k : ℕ} (hk : k ≤ K) :
    (p.row b k).val = -Lift.row ((system hx β hb).eval q) k := by
  funext i
  rw [row_val,(hp.residual hx hq (hc i) (i.val+2)).read hk]
  rfl

theorem Rep.advance (hp : p.Rep q) (hx : Seed x) (hq : Lift.Start (origin x) q)
    (hb : ∀ i : Fin 3, constantCoeff (β i) = initial x (i.val+2))
    (hc : ∀ i, (b i).Rep (β i)) (hk : n+1 ≤ K) :
    (p.advance x b n).Rep ((system hx β hb).advance n q) := by
  let S := system hx β hb
  let d := Classical.choose (S.onto (-Lift.row (S.eval q) (n+1)))
  have hd : (jac x).mulVec d = (p.row b (n+1)).val := by
    rw [hp.row hx hq hb hc hk]
    exact Classical.choose_spec (S.onto _)
  intro i
  simp only [Block.advance,reg_pack]
  have he := Scalar.solve_eq hx hd i
  have hm := Cell.rep_monomial K (n+1) (Scalar.solve x (p.row b (n+1)).val i).val
  change _root_.ECSolve.Jet.Cell.Rep _ (q i + X^(n+1)*C (d i))
  rw [← he]
  exact (((hp i).add hm).charge (Scalar.solve x (p.row b (n+1)).val i).cost).tick.reg

theorem rep_stage (hx : Seed x)
    (hb : ∀ i : Fin 3, constantCoeff (β i) = initial x (i.val+2))
    (hc : ∀ i, (b i).Rep (β i)) (hk : n ≤ K) :
    (stage x b n).Rep ((system hx β hb).stage n) := by
  induction n with
  | zero => exact rep_start _ _
  | succ n ih =>
    exact (ih (by omega)).advance hx ((system hx β hb).good n).1 hb hc hk

theorem rep_solution (hx : Seed x)
    (hb : ∀ i : Fin 3, constantCoeff (β i) = initial x (i.val+2))
    (hc : ∀ i, (b i).Rep (β i)) (i : Fin 3) :
    ((stage x b K).get i).Rep ((system hx β hb).solution i) := by
  let S := system hx β hb
  apply ((rep_stage hx hb hc (le_refl K) i).charge _).congr
  apply (cut_eq_iff K _ _).mpr
  intro j hj
  rw [Lift.System.solution,coeff_mk]
  exact S.stable j K (by omega) i

end Block
end ECSolve.Jet
