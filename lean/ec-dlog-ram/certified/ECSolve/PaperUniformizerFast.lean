import ECSolve.JetSlots

/-! Reduce the exponent cost of the inner Tate sum. Store x^(a+1)
in a register, then raise that register to k. In particular all
the data used by an argument correction are still dense jets. -/
namespace ECSolve.Jet.Cell
open PowerSeries ECIdentity ECIdentity.TateAddition ECIdentity.Boxes ECIdentity.Uniqueness
variable {L : Type*} [Field L] {K n m : ℕ}
    {x y : Cell L K} {f t : L⟦X⟧} {u : L⟦X⟧ˣ}

def nested (x : Cell L K) (a k : ℕ) :=
  let b := x.pow (a+1)
  (b.reg.pow k).charge b.cost

theorem Rep.nested (hx : x.Rep t) (a k : ℕ) :
    (x.nested a k).Rep (t^((a+1)*k)) := by
  rw [pow_mul]
  exact ((hx.pow (a+1)).reg.pow k).charge _

theorem nested_bound (x : Cell L K) {a k : ℕ} (ha : a < K) (hk : k ≤ K) :
    (x.reg.nested a k).Bound (6*(K+1)) := by
  have hb := (bound_reg x).pow (a+1)
  exact (((bound_reg (x.reg.pow (a+1))).pow k).charge
    (m := 1+(a+1)*(1+1)) hb).weaken (by omega)

def quickTailTerm (x y v : Cell L K) (a k : ℕ) :=
  let l := (numeral L K k).mul (x.nested a k)
  let r := ((y.pow k).add (v.pow k)).sub (numeral L K 2)
  (l.mul r).tick

def quickTail (x y : Cell L K) :=
  let v := y.reg.inverse
  let r := total (fun a => (total (quickTailTerm x.reg y.reg v.reg a) (K+1)).tick) K
  (r.charge (x.cost + y.cost + v.cost)).tick

theorem Rep.quickTail (hx : x.Rep t) (hy : y.Rep u.val) (ht : constantCoeff t = 0) :
    (x.quickTail y).Rep (tailSeries t u) := by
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
    exact (((rep_numeral L K j).mul (hx.reg.nested a j)).mul
      (((hy.reg.pow j).add (hy.reg.unit_inverse.reg.pow j)).sub h)).tick
  rw [cut_tail ht,tateTail_map]

theorem bound_quickTailTerm (x y v : Cell L K) {a k : ℕ} (ha : a < K) (hk : k ≤ K) :
    (quickTailTerm x.reg y.reg v.reg a k).Bound (20*(K+1)) := by
  refine ((((bound_numeral L K k).mul (nested_bound x ha hk)).mul
    ((((bound_reg y).pow k).add ((bound_reg v).pow k)).sub (bound_numeral L K 2))).tick).weaken ?_
  omega

theorem Bound.quickTail (hx : x.Bound n) (hy : y.Bound m) :
    (x.quickTail y).Bound (n+m+50*(K+1)^3) := by
  have hi := (bound_reg y).inverse
  have hcost : x.cost + y.cost + y.reg.inverse.cost ≤
      (n+m+(1+8*(K+1))) * rate K := by
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add hx hy) hi
  have hs := bound_total (N := K) (fun a ha =>
    (bound_total (N := K+1) (fun j hj =>
      bound_quickTailTerm x y y.reg.inverse ha (k := j) (by omega))).tick)
  refine ((hs.charge hcost).tick).weaken ?_
  nlinarith [Nat.zero_le (K^3),Nat.zero_le (K^2)]

end ECSolve.Jet.Cell

namespace ECSolve.Jet.Cell

open PowerSeries ECIdentity ECIdentity.TateAddition ECIdentity.TateParameter
  ECSolve.TraceRead ECIdentity.Uniqueness

variable {L : Type*} [Field L] {K m n : ℕ}

def quickDiscrepancy (t y p : Cell L K) :=
  p.sub (((lit K 1).sub p).pow 2 |>.mul (y.sub (t.quickTail p)))

def quickArgStep (t y : Cell L K) (z : L) (p : Cell L K) (k : ℕ) :=
  let r := (quickDiscrepancy t y p.reg).read k
  let a := y.read 0
  let d := -r.val / (1+2*(1-z)*a.val)
  (p.add (monomial K k d)).charge (r.cost + a.cost + 32)

def quickArgStage (t y : Cell L K) (z : L) : ℕ → Cell L K
  | 0 => lit K z
  | n+1 => quickArgStep t y z (quickArgStage t y z n) (n+1)

def quickParameter (t y : Cell L K) (z : L) :=
  ((quickArgStage t.reg y.reg z K).charge (t.cost + y.cost)).tick

variable {t y p : Cell L K} {T Y : L⟦X⟧} {U : L⟦X⟧ˣ} {z : L}

theorem Rep.quickDiscrepancy (ht : t.Rep T) (hy : y.Rep Y)
    (hp : p.Rep U.val) (hT : constantCoeff T = 0) :
    (Cell.quickDiscrepancy t y p).Rep (err T Y U) :=
  hp.sub ((((rep_one L K).sub hp).pow 2).mul (hy.sub (ht.quickTail hp hT)))

theorem Through.quickArgStep (hp : p.Through U.val n) (hn : n+1 ≤ K)
    (ht : t.Rep T) (hy : y.Rep Y) (hT : constantCoeff T = 0)
    (hU : constantCoeff U.val = z) (he : IsSeriesX T U Y) (hz : 1+z ≠ 0) :
    (quickArgStep t y z p (n+1)).Through U.val (n+1) := by
  let F := (Dense.decode p.val : L⟦X⟧)
  let c := Units.mk0 z (show z ≠ 0 from hU ▸ (U.isUnit.map constantCoeff).ne_zero)
  have hf : constantCoeff F = z := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (hp 0 (Nat.zero_le n)).trans ((coeff_zero_eq_constantCoeff_apply _).trans hU)
  let V := Chart.unit F
  have hv : V.val = F := Chart.unit_ok c.ne_zero hf
  have hv₀ : constantCoeff V.val = c.val := by rw [hv,hf]; rfl
  have hvp : p.Rep V.val := by rw [hv]; exact rfl
  have hY : (1-c.val)^2 * constantCoeff Y = c.val := by
    simpa only [show c.val = z by rfl,hU] using nodal_abscissa he
  let d := coeff (n+1) U.val - coeff (n+1) V.val
  have hj : TateChange.Jet (n+1) U.val V.val c.val d := by
    apply TateChange.Jet.of_coeff hU hv₀ _ rfl
    intro i hi
    rw [hv]
    exact (hp i (by omega)).symm
  have htop := (err_jet hT hY hj).top
  rw [(err_eq_zero _ _ _).mpr he,map_zero,zero_sub] at htop
  have hd : -((quickDiscrepancy t y p.reg).read (n+1)).val /
      (1+2*(1-z)*(y.read 0).val) = d := by
    rw [(ht.quickDiscrepancy hy hvp.reg hT).read hn,hy.first]
    apply (div_eq_iff (show 1+2*(1-z)*constantCoeff Y ≠ 0 from
      (TateChange.nodal_jac_unit hY (isUnit_iff_ne_zero.mpr hz)).ne_zero)).mpr
    rw [mul_comm]
    exact htop
  unfold Cell.quickArgStep
  dsimp only
  rw [hd]
  have hnext := (hvp.add (rep_monomial K (n+1) d)).through hn
  intro i hi
  refine (hnext i hi).trans ?_
  rw [map_add, coeff_X_pow_mul']
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
    exact add_sub_cancel _ _
  rw [ite_eq_right (by omega),add_zero,hv]
  exact hp i (by omega)

theorem rep_quickArgStage (ht : t.Rep T) (hy : y.Rep Y) (hT : constantCoeff T = 0)
    (hU : constantCoeff U.val = z) (he : IsSeriesX T U Y) (hz : 1+z ≠ 0)
    (hn : n ≤ K) : (quickArgStage t y z n).Through U.val n := by
  induction n with
  | zero =>
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj, quickArgStage,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,hU]
    simp only [lit,Dense.decode_singleton,Polynomial.coe_C,constantCoeff_C]
  | succ n ih =>
    exact (ih (by omega)).quickArgStep hn ht hy hT hU he hz

theorem Rep.quickParameter (ht : t.Rep T) (hy : y.Rep Y) (hT : constantCoeff T = 0)
    (hU : constantCoeff U.val = z) (he : IsSeriesX T U Y) (hz : 1+z ≠ 0) :
    (Cell.quickParameter t y z).Rep U.val :=
  ((rep_quickArgStage ht.reg hy.reg hT hU he hz (le_refl K)).full.charge _).tick

theorem bound_quickDiscrepancy (ht : t.Bound 1) (hy : y.Bound 1) (p : Cell L K) :
    (quickDiscrepancy t y p.reg).Bound (20+50*(K+1)^3) := by
  have hp := bound_reg p
  exact (hp.sub ((((bound_lit K (1:L)).sub hp).pow 2).mul
    (hy.sub (ht.quickTail hp)))).weaken (by omega)

theorem Bound.quickArgStep (hp : p.Bound m) (ht : t.Bound 1) (hy : y.Bound 1)
    (z : L) {k : ℕ} (hk : k ≤ K) :
    (Cell.quickArgStep t y z p k).Bound (m+100*(K+1)^3) := by
  have hr := (bound_quickDiscrepancy ht hy p).read hk
  have ha := hy.read (Nat.zero_le K)
  have hc : ((quickDiscrepancy t y p.reg).read k).cost + (y.read 0).cost + 32 ≤
      (20+50*(K+1)^3+1+(1+1)+1)*rate K := by
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add hr ha) ((by decide : 32 ≤ 100).trans (rate_base K))
  refine ((hp.add (bound_monomial K k _)).charge hc).weaken ?_
  nlinarith [Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_quickArgStage (ht : t.Bound 1) (hy : y.Bound 1) (z : L) (hn : n ≤ K) :
    (quickArgStage t y z n).Bound (1+n*(100*(K+1)^3)) := by
  induction n with
  | zero => simpa only [quickArgStage,Nat.zero_mul,Nat.add_zero] using bound_lit K z
  | succ n ih =>
    rw [quickArgStage,Nat.succ_mul,← Nat.add_assoc]
    exact (ih (by omega)).quickArgStep ht hy z hn

theorem Bound.quickParameter (ht : t.Bound m) (hy : y.Bound n) (z : L) :
    (Cell.quickParameter t y z).Bound (m+n+110*(K+1)^4) := by
  have hc : t.cost + y.cost ≤ (m+n)*rate K := by
    rw [Nat.add_mul]
    exact Nat.add_le_add ht hy
  refine (((bound_quickArgStage (bound_reg t) (bound_reg y) z (le_refl K)).charge hc).tick).weaken ?_
  nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

end ECSolve.Jet.Cell
