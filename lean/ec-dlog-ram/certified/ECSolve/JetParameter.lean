import ECSolve.JetTheta
import ECSolve.Chart

/-!
# A single marked multiplicative parameter

At order `n+1` the program uses the finite residual of its current
polynomial, then divides by the fixed nodal derivative. Agreement with
the desired formal solution at all lower orders is sufficient for that
correction. The new coefficient can be computed in every characteristic.
-/

namespace ECSolve.Jet.Cell

open PowerSeries ECIdentity ECIdentity.TateAddition ECIdentity.TateParameter
  ECSolve.TraceRead ECIdentity.Uniqueness

variable {L : Type*} [Field L] {K m n : ℕ}

def discrepancy (t y p : Cell L K) :=
  p.sub (((lit K 1).sub p).pow 2 |>.mul (y.sub (t.tail p)))

def argStep (t y : Cell L K) (z : L) (p : Cell L K) (k : ℕ) :=
  let r := (discrepancy t y p.reg).read k
  let a := y.read 0
  let d := -r.val / (1+2*(1-z)*a.val)
  (p.add (monomial K k d)).charge (r.cost + a.cost + 32)

def argStage (t y : Cell L K) (z : L) : ℕ → Cell L K
  | 0 => lit K z
  | n+1 => argStep t y z (argStage t y z n) (n+1)

def parameter (t y : Cell L K) (z : L) :=
  ((argStage t.reg y.reg z K).charge (t.cost + y.cost)).tick

variable {t y p : Cell L K} {T Y : L⟦X⟧} {U : L⟦X⟧ˣ} {z : L}

theorem Rep.discrepancy (ht : t.Rep T) (hy : y.Rep Y)
    (hp : p.Rep U.val) (hT : constantCoeff T = 0) :
    (Cell.discrepancy t y p).Rep (err T Y U) :=
  hp.sub ((((rep_one L K).sub hp).pow 2).mul (hy.sub (ht.tail hp hT)))

/-- Agreement through order `n` for an intermediate approximation. -/
def Through (p : Cell L K) (F : L⟦X⟧) (n : ℕ) :=
  ∀ j ≤ n, coeff j (Dense.decode p.val : L⟦X⟧) = coeff j F

theorem Rep.through {F : L⟦X⟧} (h : p.Rep F) (hn : n ≤ K) : p.Through F n := by
  intro j hj
  rw [Polynomial.coeff_coe]
  exact h.coeff (hj.trans hn)

theorem Through.full {F : L⟦X⟧} (h : p.Through F K) : p.Rep F :=
  (cut_eq_iff K _ _).mpr (fun j hj => h j (by omega))

theorem Through.argStep (hp : p.Through U.val n) (hn : n+1 ≤ K)
    (ht : t.Rep T) (hy : y.Rep Y) (hT : constantCoeff T = 0)
    (hU : constantCoeff U.val = z) (he : IsSeriesX T U Y) (hz : 1+z ≠ 0) :
    (argStep t y z p (n+1)).Through U.val (n+1) := by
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
  have hd : -((discrepancy t y p.reg).read (n+1)).val /
      (1+2*(1-z)*(y.read 0).val) = d := by
    rw [(ht.discrepancy hy hvp.reg hT).read hn,hy.first]
    apply (div_eq_iff (show 1+2*(1-z)*constantCoeff Y ≠ 0 from
      (TateChange.nodal_jac_unit hY (isUnit_iff_ne_zero.mpr hz)).ne_zero)).mpr
    rw [mul_comm]
    exact htop
  unfold Cell.argStep
  dsimp only
  rw [hd]
  have hnext := (hvp.add (rep_monomial K (n+1) d)).through hn
  intro i hi
  refine (hnext i hi).trans ?_
  rw [map_add, coeff_X_pow_mul']
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
    exact add_sub_cancel _ _
  rw [if_neg (by omega),add_zero,hv]
  exact hp i (by omega)

theorem rep_argStage (ht : t.Rep T) (hy : y.Rep Y) (hT : constantCoeff T = 0)
    (hU : constantCoeff U.val = z) (he : IsSeriesX T U Y) (hz : 1+z ≠ 0)
    (hn : n ≤ K) : (argStage t y z n).Through U.val n := by
  induction n with
  | zero =>
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj, argStage,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,hU]
    simp only [lit,Dense.decode_singleton,Polynomial.coe_C,constantCoeff_C]
  | succ n ih =>
    exact (ih (by omega)).argStep hn ht hy hT hU he hz

theorem Rep.parameter (ht : t.Rep T) (hy : y.Rep Y) (hT : constantCoeff T = 0)
    (hU : constantCoeff U.val = z) (he : IsSeriesX T U Y) (hz : 1+z ≠ 0) :
    (Cell.parameter t y z).Rep U.val :=
  ((rep_argStage ht.reg hy.reg hT hU he hz (le_refl K)).full.charge _).tick

theorem bound_discrepancy (ht : t.Bound 1) (hy : y.Bound 1) (p : Cell L K) :
    (discrepancy t y p.reg).Bound (20+50*(K+1)^4) := by
  have hp := bound_reg p
  exact (hp.sub ((((bound_lit K (1:L)).sub hp).pow 2).mul
    (hy.sub (ht.tail hp)))).weaken (by omega)

theorem Bound.argStep (hp : p.Bound m) (ht : t.Bound 1) (hy : y.Bound 1)
    (z : L) {k : ℕ} (hk : k ≤ K) :
    (Cell.argStep t y z p k).Bound (m+100*(K+1)^4) := by
  have hr := (bound_discrepancy ht hy p).read hk
  have ha := hy.read (Nat.zero_le K)
  have hc : ((discrepancy t y p.reg).read k).cost + (y.read 0).cost + 32 ≤
      (20+50*(K+1)^4+1+(1+1)+1)*rate K := by
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add hr ha) ((by decide : 32 ≤ 100).trans (rate_base K))
  refine ((hp.add (bound_monomial K k _)).charge hc).weaken ?_
  nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_argStage (ht : t.Bound 1) (hy : y.Bound 1) (z : L) (hn : n ≤ K) :
    (argStage t y z n).Bound (1+n*(100*(K+1)^4)) := by
  induction n with
  | zero => simpa only [argStage,Nat.zero_mul,Nat.add_zero] using bound_lit K z
  | succ n ih =>
    rw [argStage,Nat.succ_mul,← Nat.add_assoc]
    exact (ih (by omega)).argStep ht hy z hn

theorem Bound.parameter (ht : t.Bound m) (hy : y.Bound n) (z : L) :
    (Cell.parameter t y z).Bound (m+n+110*(K+1)^5) := by
  have hc : t.cost + y.cost ≤ (m+n)*rate K := by
    rw [Nat.add_mul]
    exact Nat.add_le_add ht hy
  refine (((bound_argStage (bound_reg t) (bound_reg y) z (le_refl K)).charge hc).tick).weaken ?_
  nlinarith [Nat.zero_le (K^5),Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

end ECSolve.Jet.Cell
