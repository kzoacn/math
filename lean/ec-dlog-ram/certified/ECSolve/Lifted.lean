import ECSolve.Panel

/-!
# The normalized theta net of a marked family

The actual coefficients of the represented curve, each abscissa, both
axes of every pair and the sign of every ordinate are kept together.
-/

noncomputable section
namespace ECSolve.Chart.Path

open PowerSeries ECIdentity ECIdentity.TateAddition ECIdentity.TateParameter
  ECIdentity.NodalDet ECIdentity.Uniqueness ECIdentity.Scales

variable {ι K : Type*} [Field K] [LinearOrder ι] {z : ι → K} {o : ι}
    (P : Path z o) (h : Seeds z o)

def pair (i j : ι) : K⟦X⟧ˣ :=
  if i < j then unit (thetaSeries (P.main h).t (P.arg h i * P.arg h j)) else 1

theorem pair_eq {i j : ι} (hij : i < j) :
    (P.pair h i j).val = thetaSeries (P.main h).t (P.arg h i * P.arg h j) := by
  have hs : IsUnit (P.target h i - P.target h j) := by
    rw [isUnit_iff_constantCoeff,map_sub,P.target_start,P.target_start]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h.sep _ _ hij.ne))
  have ht := (pair_units (P.arg_X h i) (P.arg_X h j) hs).2
  rw [isUnit_iff_constantCoeff,map_sub,map_one,map_mul,P.arg_start,P.arg_start] at ht
  rw [pair,if_pos hij]
  exact unit_ok (isUnit_iff_ne_zero.mp ht)
    (by rw [theta_constant (P.main h).ht,Units.val_mul,map_mul,P.arg_start,P.arg_start])

theorem pair_start (i j : ι) : constantCoeff (P.pair h i j).val =
    if i < j then 1 - z i * z j else 1 := by
  split
  next hij =>
    rw [P.pair_eq h hij,theta_constant (P.main h).ht,Units.val_mul,map_mul,P.arg_start,P.arg_start]
  next hij => simp [pair,hij]

variable [Fintype ι]

def net := seriesNet (P.main h).t (P.main h).g (P.arg h) (P.single h) (P.pair h)

theorem one (i : ι) : P.net h (axis i) = 1 := series_single _ _ _ _ _ (P.single_eq h i)

theorem two_axes {i j : ι} (hij : i ≠ j) : P.net h (axis i + axis j) = 1 := by
  rcases lt_or_gt_of_ne hij with ht|ht
  · exact series_pair _ _ _ _ ht (P.pair_eq h ht)
  rw [add_comm]
  exact series_pair _ _ _ _ ht (P.pair_eq h ht)

theorem multiples (j : Fin 3) : P.net h ((j.val+2) • axis o) = entries P.a P.r P.s j :=
  (P.main h).entries _ _ (P.pair h) _ (P.at_anchor h) (P.single_eq h o) j

def frame : Frame (ι → ℤ) K⟦X⟧ where
  W := P.net h
  e := axis o
  a := P.a
  s := P.s
  r := P.r
  ha := (P.unit_a h).ne_zero
  hs := (P.unit_s h).ne_zero
  law := series_full (P.main h).ht _ _ _ _
  origin := series_zero (P.main h).ht _ _ _ _
  odd := series_odd (P.main h).ht _ _ _ _
  one := P.one h _
  two := by rw [← two_nsmul]; exact P.multiples h 0
  three := by rw [show axis o + axis o + axis o = 3 • axis o by abel]; exact P.multiples h 1
  four := by
    rw [show axis o + axis o + axis o + axis o = 4 • axis o by abel]
    exact P.multiples h 2

theorem abscissa (i : ι) : (P.frame h).X (axis i) = P.ξ i := by
  have ha (j : ι) :
      IsSeriesX (P.main h).t (argument (axis j) (P.arg h)) (P.target h j) := by
    rw [axis_eq,basis_argument]
    exact P.arg_X h j
  have he := series_polar (P.main h).ht (P.main h).g (P.arg h) (P.single h) (P.pair h)
    (axis i) (axis o) (P.main h).scale (ha i) (ha o)
  change P.net h (axis i + axis o) * P.net h (axis i - axis o) =
    (P.main h).γ.val^2 * (P.target h o - P.target h i) *
      P.net h (axis i)^2 * P.net h (axis o)^2 at he
  change -(P.net h (axis i + axis o) * P.net h (axis i - axis o)) = _
  rw [he,P.one,P.one,one_pow,mul_one,mul_one,← mul_neg,neg_sub]
  exact P.relative h i

theorem ordinate_exists {i : ι} (hi : i ≠ o) :
    ∃ y, (P.frame h).Mark (axis i) (P.ξ i) y :=
  (P.frame h).choose_ordinate (axis i) (P.one h i) (P.two_axes h hi)
    (P.abscissa h i) (P.unit_a h)

def ordinate {i : ι} (hi : i ≠ o) := Classical.choose (P.ordinate_exists h hi)

theorem mark {i : ι} (hi : i ≠ o) :
    (P.frame h).Mark (axis i) (P.ξ i) (P.ordinate h hi) :=
  Classical.choose_spec (P.ordinate_exists h hi)

theorem equation {i : ι} (hi : i ≠ o) :
    cubic P.a P.r P.s (P.ξ i) (P.ordinate h hi) = 0 := (P.mark h hi).equation

theorem start_double (i : ι) :
    constantCoeff (P.net h (axis i+axis i)) = initial (z i) 2 := by
  have ht := congrArg constantCoeff (net_axis (P.main h).t (P.main h).g (P.arg h)
    (P.single h) (P.pair h) i (P.single_eq h i) (by decide : 0 < 2))
  rw [two_nsmul,map_mul,map_pow,theta_constant (P.main h).ht,P.arg_start,map_mul,map_mul,
    map_pow,(P.main h).hg,one_pow,one_mul,map_pow,P.arg_start,theta_constant (P.main h).ht,
    Units.val_pow_eq_pow_val,map_pow,P.arg_start] at ht
  exact (eq_div_iff (pow_ne_zero _ (h.unit i))).mpr ht

theorem start_regular {i : ι} (hi : i ≠ o) :
    2 * constantCoeff (P.ordinate h hi) + r₀ (z o) * constantCoeff (P.ξ i) + a₀ (z o) ≠ 0 := by
  have ht := congrArg constantCoeff (P.mark h hi).doubled
  change constantCoeff (P.net h (axis i+axis i)) =
    constantCoeff (2 * P.ordinate h hi + P.r * P.ξ i + P.a) at ht
  rw [P.start_double,map_add,map_add,map_mul,map_ofNat,map_mul,P.hr,P.ha] at ht
  rw [← ht]
  exact initial_two (h.live i) (h.unit i) (by rw [add_comm]; exact h.neg i)

end ECSolve.Chart.Path
