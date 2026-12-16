import ECIdentity.TateModel

/-!
# Transport of the Tate series along coefficient homomorphisms

The coefficient assembled at order n uses a finite expression at that
order. These finite expressions commute with every coefficient map. The
regular quotient uses its identity after the factor 1-Z has been removed.
It therefore commutes with noninjective maps even when Z maps to one.
-/

noncomputable section
namespace ECIdentity.SeriesTransport

open ECIdentity.TateAddition (assemble unitMap unitMap_val thetaSeries lambdaSeries
  tailSeries dotSeries IsSeriesX)
open ECIdentity.Flatten (geomSeries ratio)
open ECIdentity.TateModel (Coordinates)
open PowerSeries (map)

variable {R S ι : Type*} [CommRing R] [CommRing S]

/-! ## Coefficientwise assembly -/

theorem assemble_map (f : R →+* S) (a : ℕ → PowerSeries R) :
    map f (assemble a) = assemble (fun n => map f (a n)) := by
  ext n
  simp only [assemble, PowerSeries.coeff_map, PowerSeries.coeff_mk]

theorem theta_map (f : R →+* S) (t : PowerSeries R) (z : (PowerSeries R)ˣ) :
    map f (thetaSeries t z) = thetaSeries (map f t) (unitMap (map f) z) := by
  simp only [thetaSeries, assemble_map, TateAddition.th_map]

theorem lambda_map (f : R →+* S) (t : PowerSeries R) :
    map f (lambdaSeries t) = lambdaSeries (map f t) := by
  simp only [lambdaSeries, assemble_map, TateAddition.jacobi_map]

theorem tail_map (f : R →+* S) (t : PowerSeries R) (z : (PowerSeries R)ˣ) :
    map f (tailSeries t z) = tailSeries (map f t) (unitMap (map f) z) := by
  simp only [tailSeries, assemble_map, TateAddition.tateTail_map]

theorem dot_map (f : R →+* S) (t : PowerSeries R) (z : (PowerSeries R)ˣ)
    (c : PowerSeries R) :
    map f (dotSeries t z c) = dotSeries (map f t) (unitMap (map f) z) (map f c) := by
  simp only [dotSeries, assemble_map, TateAddition.dot_map]

theorem map_X (f : R →+* S) {t X : PowerSeries R} {U : (PowerSeries R)ˣ}
    (h : IsSeriesX t U X) :
    IsSeriesX (map f t) (unitMap (map f) U) (map f X) := by
  unfold IsSeriesX at h
  have he := congrArg (map f) h
  rw [map_mul, map_pow, map_sub, map_one, map_sub, tail_map] at he
  exact he

theorem geom_map (f : R →+* S) (t : PowerSeries R) (z : (PowerSeries R)ˣ) (n : ℕ) :
    map f (geomSeries t z n) = geomSeries (map f t) (unitMap (map f) z) n := by
  simp only [geomSeries, assemble_map, Flatten.geom_map]

/-- No assumption on 1-Z before or after mapping is needed. -/
theorem ratio_map (f : R →+* S) (t : PowerSeries R) (z : (PowerSeries R)ˣ) (n : ℕ) :
    map f (ratio t z n) = ratio (map f t) (unitMap (map f) z) n := by
  have he := congrArg (map f) ((Flatten.ratio_iff t z n _).mp rfl)
  rw [map_mul, geom_map, geom_map] at he
  exact (Flatten.ratio_iff _ _ _ _).mpr he

/-! ## The fixed bases of a branch -/

variable {x : ι → PowerSeries R} {y : ι → PowerSeries S}

theorem g_map (f : R →+* S) (P : Coordinates x) (Q : Coordinates y)
    (ht : map f P.t = Q.t) (hg : map f P.γ.val = Q.γ.val) :
    unitMap (map f) P.g = Q.g := by
  apply Units.ext
  rw [unitMap_val, P.g_val, Q.g_val, map_mul, lambda_map, ht, hg]

theorem points_map (f : R →+* S) (P : Coordinates x) (Q : Coordinates y)
    (hu : ∀ i e, map f (P.U i e).val = (Q.U i e).val) (ε : ι → Bool) :
    unitMap (map f) ∘ P.points ε = Q.points ε := by
  funext i
  exact Units.ext (hu i (ε i))

theorem single_map (f : R →+* S) (P : Coordinates x) (Q : Coordinates y)
    (ht : map f P.t = Q.t) (hu : ∀ i e, map f (P.U i e).val = (Q.U i e).val)
    (ε : ι → Bool) :
    unitMap (map f) ∘ P.single ε = Q.single ε := by
  funext i
  have hi : unitMap (map f) (P.points ε i) = Q.points ε i :=
    congrFun (points_map f P Q hu ε) i
  apply Units.ext
  rw [Function.comp_apply, unitMap_val, P.single_val, Q.single_val, theta_map, ht, hi]

variable [Fintype ι] [LinearOrder ι]

theorem pair_map (f : R →+* S) (P : Coordinates x) (Q : Coordinates y)
    (px : ∀ i j, i < j → IsUnit (x j - x i)) (py : ∀ i j, i < j → IsUnit (y j - y i))
    (ht : map f P.t = Q.t) (hu : ∀ i e, map f (P.U i e).val = (Q.U i e).val)
    (ε : ι → Bool) :
    (fun i => unitMap (map f) ∘ P.pair px ε i) = Q.pair py ε := by
  funext i j
  rw [Function.comp_apply]
  by_cases hij : i < j
  · have hm (r : ι) : unitMap (map f) (P.points ε r) = Q.points ε r :=
      congrFun (points_map f P Q hu ε) r
    apply Units.ext
    rw [unitMap_val, P.pair_val px ε hij, Q.pair_val py ε hij, theta_map,
      ht, map_mul, hm, hm]
  · simp only [Coordinates.pair, dif_neg hij, map_one]

omit [LinearOrder ι] in
theorem Z_map (f : R →+* S) (P : Coordinates x) (Q : Coordinates y)
    (hu : ∀ i e, map f (P.U i e).val = (Q.U i e).val) (ε : ι → Bool) (v : ι → ℤ) :
    unitMap (map f) (P.Z ε v) = Q.Z ε v := by
  rw [Coordinates.Z, Coordinates.Z, TateAddition.argument_map, points_map f P Q hu]

theorem scale_map (f : R →+* S) (P : Coordinates x) (Q : Coordinates y)
    (px : ∀ i j, i < j → IsUnit (x j - x i)) (py : ∀ i j, i < j → IsUnit (y j - y i))
    (ht : map f P.t = Q.t) (hg : map f P.γ.val = Q.γ.val)
    (hu : ∀ i e, map f (P.U i e).val = (Q.U i e).val)
    (ε : ι → Bool) (v : ι → ℤ) :
    unitMap (map f) (Scales.thetaScale v P.g (P.points ε) (P.single ε) (P.pair px ε)) =
      Scales.thetaScale v Q.g (Q.points ε) (Q.single ε) (Q.pair py ε) := by
  rw [TateAddition.scale_map, g_map f P Q ht hg, points_map f P Q hu,
    single_map f P Q ht hu, pair_map f P Q px py ht hu]

theorem multiplier_map (f : R →+* S) (P : Coordinates x) (Q : Coordinates y)
    (px : ∀ i j, i < j → IsUnit (x j - x i)) (py : ∀ i j, i < j → IsUnit (y j - y i))
    (ht : map f P.t = Q.t) (hg : map f P.γ.val = Q.γ.val)
    (hu : ∀ i e, map f (P.U i e).val = (Q.U i e).val)
    (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) :
    map f (P.multiplier px ε n v) = Q.multiplier py ε n v := by
  simp only [Coordinates.multiplier, ← unitMap_val, Scales.quotient_eq, map_mul, map_inv,
    scale_map f P Q px py ht hg hu]

/-! ## Individual net and quotient formulas -/

theorem net_map (f : R →+* S) (P : Coordinates x) (Q : Coordinates y)
    (px : ∀ i j, i < j → IsUnit (x j - x i)) (py : ∀ i j, i < j → IsUnit (y j - y i))
    (ht : map f P.t = Q.t) (hg : map f P.γ.val = Q.γ.val)
    (hu : ∀ i e, map f (P.U i e).val = (Q.U i e).val)
    (ε : ι → Bool) (v : ι → ℤ) :
    map f (P.net px ε v) = Q.net py ε v := by
  rw [Coordinates.net, Coordinates.net, map_mul, theta_map, ht, Z_map f P Q hu,
    Coordinates.scale, Coordinates.scale, ← unitMap_val, scale_map f P Q px py ht hg hu]

theorem regular_map (f : R →+* S) (P : Coordinates x) (Q : Coordinates y)
    (px : ∀ i j, i < j → IsUnit (x j - x i)) (py : ∀ i j, i < j → IsUnit (y j - y i))
    (ht : map f P.t = Q.t) (hg : map f P.γ.val = Q.γ.val)
    (hu : ∀ i e, map f (P.U i e).val = (Q.U i e).val)
    (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) :
    map f (P.regular px ε n v) = Q.regular py ε n v := by
  rw [Coordinates.regular, Coordinates.regular, map_mul, ratio_map, ht, Z_map f P Q hu,
    multiplier_map f P Q px py ht hg hu]

#print axioms assemble_map
#print axioms theta_map
#print axioms lambda_map
#print axioms tail_map
#print axioms dot_map
#print axioms map_X
#print axioms geom_map
#print axioms ratio_map
#print axioms g_map
#print axioms points_map
#print axioms single_map
#print axioms pair_map
#print axioms Z_map
#print axioms scale_map
#print axioms multiplier_map
#print axioms net_map
#print axioms regular_map

end ECIdentity.SeriesTransport
end
