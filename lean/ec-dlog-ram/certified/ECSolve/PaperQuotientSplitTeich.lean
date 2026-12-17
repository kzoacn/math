import ECSolve.PaperQuotientSplitRecovery
import ECSolve.PaperTeichCompact

noncomputable section
namespace ECSolve.ShortBox.Teich
open Primary ECIdentity Uniqueness
variable (B : Presentation) (D : ℕ)

def down : RingAt B D →+* B.K :=
  Ideal.Quotient.lift _ (red B) (by
    intro x hx
    rw [ideal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
    obtain ⟨u,rfl⟩ := hx
    rw [map_mul,map_pow,map_natCast,CharP.cast_eq_zero B.K B.p,zero_pow (by omega),zero_mul])

theorem down_lift (x : B.K) : down B D (lift B D x) = x :=
  (model B).reduction (d := B.degree) B.card (D.factorization B.p) x

theorem proj_surj : Function.Surjective (proj B D) :=
  (Ideal.Quotient.mk_surjective).comp AdjoinRoot.mk_surjective

def reprPoly (x : RingAt B D) := compact B D ((proj_surj B D x).choose)

theorem proj_repr (x : RingAt B D) : proj B D (reprPoly B D x) = x := by
  rw [reprPoly,compact_proj]
  exact (proj_surj B D x).choose_spec

theorem exact_div (hD : 0 < D) (x : RingAt B D) :
    recover B D (reprPoly B D (D*x)) = down B D x := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact recover_ok B hD (n := height B D) (Nat.le_mul_of_pos_left _ B.degree_pos)
    _ y (proj_repr B D _)


abbrev Jet (R : Type*) [CommRing R] (M : ℕ) :=
  PowerSeries R ⧸ Ideal.span ({PowerSeries.X ^ (M+1)} : Set (PowerSeries R))

variable (M : ℕ)
def jetDown : Jet (RingAt B D) M →+* Jet B.K M :=
  Ideal.Quotient.lift _ ((cut B.K M).comp (PowerSeries.map (down B D))) (by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y,rfl⟩ := hx
    rw [RingHom.comp_apply,map_mul,map_pow,PowerSeries.map_X,map_mul,map_pow,
      cut_nilpotent _ PowerSeries.constantCoeff_X,zero_mul])

def series (x : PowerSeries B.K) : PowerSeries (RingAt B D) :=
  PowerSeries.mk fun n => lift B D (PowerSeries.coeff n x)

theorem down_series (x : PowerSeries B.K) :
    PowerSeries.map (down B D) (series B D x) = x := by
  ext i
  rw [PowerSeries.coeff_map,series,PowerSeries.coeff_mk,down_lift]

def unitSeries (x : (PowerSeries B.K)ˣ) : (PowerSeries (RingAt B D))ˣ :=
  (show IsUnit (series B D x.val) by
    rw [PowerSeries.isUnit_iff_constantCoeff,series,PowerSeries.constantCoeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff]
    exact (x.isUnit.map PowerSeries.constantCoeff).map (lift B D)).unit

def unitJet (x : (PowerSeries B.K)ˣ) :=
  TateAddition.unitMap (cut (RingAt B D) M) (unitSeries B D x)

theorem down_unit (x : (PowerSeries B.K)ˣ) :
    TateAddition.unitMap (jetDown B D M) (unitJet B D M x) =
      TateAddition.unitMap (cut B.K M) x := by
  ext
  exact congrArg (cut B.K M) (down_series B D x.val)

def reprSeries {R : Type*} [CommRing R] (x : Jet R M) :=
  (Ideal.Quotient.mk_surjective x).choose

theorem cut_repr {R : Type*} [CommRing R] (x : Jet R M) :
    cut R M (reprSeries M x) = x := (Ideal.Quotient.mk_surjective x).choose_spec

theorem cut_eq {R : Type*} [CommRing R] (x y : PowerSeries R) :
    cut R M x = cut R M y ↔ ∀ i, i < M+1 → PowerSeries.coeff i x = PowerSeries.coeff i y := by
  rw [cut,Ideal.Quotient.eq,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero]

def jetRecover (x : Jet (RingAt B D) M) :=
  cut B.K M (PowerSeries.mk fun i =>
    recover B D (reprPoly B D (PowerSeries.coeff i (reprSeries M x))))

theorem jet_exact (hD : 0 < D) (x : Jet (RingAt B D) M) :
    jetRecover B D M (D*x) = jetDown B D M x := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  change jetRecover B D M (D*cut _ M y) = cut B.K M (PowerSeries.map (down B D) y)
  rw [jetRecover,cut_eq]
  intro i hi
  have he : cut _ M (reprSeries M ((D:Jet (RingAt B D) M)*cut _ M y)) = cut _ M ((D:PowerSeries (RingAt B D))*y) := by
    rw [cut_repr,map_mul,map_natCast]
  rw [PowerSeries.coeff_mk,(cut_eq M _ _).mp he i hi,← nsmul_eq_mul,map_nsmul,
    nsmul_eq_mul,exact_div B D hD,PowerSeries.coeff_map]

end ECSolve.ShortBox.Teich
namespace ECSolve.FineDigits.Signed

open ECIdentity Uniqueness ShortBox Teich Lifted Grid Primary Finset
variable (B : Presentation) {A M g m h k D : ℕ}
  (q : Fin k → Choice g) (u : Fin h → (PowerSeries B.K)ˣ)
  (z : Fin k → (PowerSeries B.K)ˣ) (b : Fin k → ℕ)
  (e : Layout (Slots h q) (Fin k) m) (l : Level A m)

def weightedJet (t : PowerSeries B.K) (M D : ℕ) :=
  let N := Free.mass l (2*g) (levels e q)
  ∑ s ∈ Fintype.piFinset (fun j => signs (q j)),
    ∑ p ∈ Free.space A (radius A m D) (2*g) (levels e q),
      (Grid.coeff l p : Jet (RingAt B N) M) *
        separated q (unitJet B N M ∘ u) (unitJet B N M ∘ z) b e M (A^2+1)
          (cut _ M (series B N t)) s (output A (levels e q) p)

def readJet (t : PowerSeries B.K) (M D : ℕ) :=
  jetRecover B (Free.mass l (2*g) (levels e q)) M (weightedJet B q u z b e l t M D)

theorem readJet_eq {t : PowerSeries B.K} (ht : t.constantCoeff = 0)
    (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2) :
    readJet B q u z b e l t M D =
      amplitude q (TateAddition.unitMap (cut B.K M) ∘ u)
        (TateAddition.unitMap (cut B.K M) ∘ z) b (A^2+1) M (cut B.K M t) := by
  let N := Free.mass l (2*g) (levels e q)
  have ht' : (series B N t).constantCoeff = 0 := by
    rw [series,PowerSeries.constantCoeff_mk,PowerSeries.coeff_zero_eq_constantCoeff,ht,map_zero]
  have he : jetDown B N M (cut _ M (series B N t)) = cut B.K M t :=
    congrArg (cut B.K M) (down_series B N t)
  unfold readJet weightedJet
  rw [recover_amplitude _ _ _ _ _ _ (cut_nilpotent _ ht' M) ha hb hy hc
    (jetDown B N M) _ (jet_exact B N M (Free.mass_pos l _)),he]
  congr 1 <;> funext j <;> exact down_unit B N M _


end ECSolve.FineDigits.Signed
