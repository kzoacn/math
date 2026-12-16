import ECSolve.PaperGridDamping

namespace ECSolve.ShortBox.Lifted
open Finset
variable {A m V g p : ℕ} (l : Level A m)

def Level.fieldWeight (K : Type*) [Field K] (i : Fin (cutoff A m+1)) : K :=
  (l.weight i:K) / (l.D:K)

theorem Level.field_mass (K : Type*) [Field K] [CharP K p] (hp : ¬p ∣ l.D)
    (z : Label A m) :
    ∑ u ∈ fiber A (cutoff A m) z, l.fieldWeight K (index (cutoff A m) u) = 1 := by
  have hn : (l.D:K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hp
  simp only [fieldWeight,← sum_div,← Int.cast_sum,Level.mass,Int.cast_natCast,div_self hn]

namespace Grid.Free

theorem regular (h : p.Prime) (ha : ¬p ∣ A^2+1) (hp : ¬p ∣ l.D)
    (d : Fin m → ℕ) : ¬p ∣ mass l g d := by
  intro he
  rcases h.dvd_mul.mp he with hl|hr
  · exact hp (h.dvd_of_dvd_pow hl)
  · exact ha (h.dvd_of_dvd_pow hr)

variable {K : Type*} [Field K] [CharP K p]

def direct (K : Type*) [Field K] (V g : ℕ) (d : Fin m → ℕ) (F : Point m g → K) :=
  (∑ y ∈ space A V g d,
    (∏ i, l.fieldWeight K (index (cutoff A m) (y.1 i))) * F y) /
      ((A^2+1:ℕ):K)^count g d

theorem direct_eq (d : Fin m → ℕ) (hd : ∀ i, d i ≤ g) (h : p.Prime)
    (ha : ¬p ∣ A^2+1) (hp : ¬p ∣ l.D) (S : Finset (Vec m)) (F : Vec m → K)
    (hs : ∀ x, F x ≠ 0 → x ∈ S) (hc : ∀ x, F x ≠ 0 → Covers A V d x)
    (G : Point m g → K) (hg : ∀ y ∈ space A V g d, G y = F (output A d y)) :
    direct l K V g d G = ∑ x ∈ S, F x := by
  have hm : (mass l g d:K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K p _).mp (regular l h ha hp d)
  have he := assemble (V := V) l d hd S F hs hc
  rw [flatten] at he
  unfold direct
  simp only [Level.fieldWeight,prod_div_distrib,← Int.cast_prod,← coeff_prod,prod_const,
    card_univ,Fintype.card_fin,div_mul_eq_mul_div,← sum_div,← div_mul_eq_div_div]
  rw [sum_congr rfl (fun y hy => congrArg ((coeff l y:K) * ·) (hg y hy)),he]
  simpa [mass] using mul_div_cancel_left₀ (∑ x ∈ S, F x) hm
end Grid.Free
end ECSolve.ShortBox.Lifted

noncomputable section
namespace ECSolve.ShortBox.Teich
open Primary Polynomial TraceCRT BinaryTwo.Synthetic
variable (B : Presentation) {D : ℕ}

theorem precision_one (h : ¬B.p ∣ D) : precision B D = B.p := by
  simp [precision,height,Nat.factorization_eq_zero_of_not_dvd h]

theorem direct_digit (h : ¬B.p ∣ D) (x : B.K) :
    digit B D x = integer (poly (List.ofFn x.coeffs)) := by
  let f := integer (poly (List.ofFn x.coeffs))
  have he : B.p ^ height B D = 1 := by simp [height,Nat.factorization_eq_zero_of_not_dvd h]
  have hi : fast B D f 1 = compact B D f := by
    rw [fast,fast]
    simp
  change compact B D (fast B D f _) = _
  rw [he,hi]
  have hr (p : ℤ[X]) : compact B D p =
      integer (p.map (Int.castRingHom (ZMod B.p)) %ₘ poly B.modulus.cs) := by
    unfold compact
    rw [precision_one B h,map_modByMonic _ (monic B),modulus,integer_map]
  rw [hr,hr,integer_map]
  unfold f
  rw [integer_map]
  have hd : (poly (List.ofFn x.coeffs)).degree < (poly B.modulus.cs).degree := by
    rw [degree_eq_natDegree B.modulus.monic.ne_zero,B.modulus.degree]
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (BinaryCircle.VectorField.repr_degree B.degree_pos x))
  rw [(modByMonic_eq_self_iff B.modulus.monic).mpr hd,(modByMonic_eq_self_iff B.modulus.monic).mpr hd]

theorem direct_recover (h : ¬B.p ∣ D) (w : ℤ[X]) :
    recover B D w = eval₂ (Int.castRingHom B.K) B.modulus.gen w / (D:B.K) := by
  have he : divideCoeffs (w %ₘ modulus B) 1 = w %ₘ modulus B := by
    simpa using divideCoeffs_mul 1 one_ne_zero (w %ₘ modulus B)
  simp only [recover,Nat.factorization_eq_zero_of_not_dvd h,pow_zero,Nat.cast_one,he,
    Nat.div_one]
  rw [← AdjoinRoot.modByMonicHom_mk (monic B),AdjoinRoot.mk_leftInverse (monic B),
    red,AdjoinRoot.lift_mk]
end ECSolve.ShortBox.Teich
