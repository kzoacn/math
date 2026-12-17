import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The parity ambiguity for two-point polarization

After the single, double and pair values have been fixed, polarization
determines the square of every entry. The remaining ambiguity consists
exactly of sign choices on the parity classes. We give two independent
ways of resolving it: a specialization test on representatives and a
restricted four-argument net identity.

The objects called polarized here need not satisfy all elliptic net
identities. The counterexample concerns only the two-point assumptions.
-/

noncomputable section

namespace ECIdentity.Uniqueness

open scoped Classical

variable {A K : Type*} [AddCommGroup A] [Field K]
variable {T : Set A} {X U V h : A → K} {s t : A}

/-- Only the two-point law is imposed, for nonzero input indices. -/
structure Polarized (U X : A → K) (T : Set A) : Prop where
  zero : U 0 = 0
  odd : ∀ x, U (-x) = - U x
  generic : ∀ x, x ≠ 0 → U x ≠ 0
  single : ∀ s ∈ T, U s = 1
  pair : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → U (s+t) = 1
  polar : ∀ x y, x ≠ 0 → y ≠ 0 →
    U (x+y) * U (x-y) = (X y - X x) * U x ^ 2 * U y ^ 2

/-- Extend the quotient across the identically zero generic index. -/
def ratio (U V : A → K) (x : A) : K := if x = 0 then 1 else V x / U x

/-- The quotient law initially excludes both zero and opposite inputs. -/
structure QuotientLaw (h : A → K) (T : Set A) : Prop where
  zero : h 0 = 1
  even : ∀ x, h (-x) = h x
  nz : ∀ x, h x ≠ 0
  single : ∀ s ∈ T, h s = 1
  double : ∀ s ∈ T, h (s+s) = 1
  pair : ∀ s ∈ T, ∀ t ∈ T, h (s+t) = 1
  regular : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
    h (x+y) * h (x-y) = h x ^ 2 * h y ^ 2

theorem ratio_mul (hu : Polarized U X T) (hv : Polarized V X T) (x : A) :
    ratio U V x * U x = V x := by
  by_cases hx : x = 0
  · subst x
    simp [hu.zero, hv.zero]
  · rw [ratio, if_neg hx, div_mul_cancel₀ _ (hu.generic x hx)]

private theorem ratio_at (hu : Polarized U X T) (V : A → K) {x : A} (he : V x = U x) :
    ratio U V x = 1 := by
  by_cases hx : x = 0
  · rw [ratio, if_pos hx]
  · rw [ratio, if_neg hx, he, div_self (hu.generic x hx)]

theorem quotient_law (hu : Polarized U X T) (hv : Polarized V X T)
    (hd : ∀ s ∈ T, V (s+s) = U (s+s)) : QuotientLaw (ratio U V) T where
  zero := by rw [ratio, if_pos rfl]
  even x := by simp [ratio, hv.odd, hu.odd]
  nz x := by
    by_cases hx : x = 0
    · rw [ratio, if_pos hx]
      exact one_ne_zero
    · rw [ratio, if_neg hx]
      exact div_ne_zero (hv.generic x hx) (hu.generic x hx)
  single s hs := ratio_at hu V ((hv.single s hs).trans (hu.single s hs).symm)
  double s hs := ratio_at hu V (hd s hs)
  pair s hs t ht := by
    by_cases hst : s = t
    · subst t
      exact ratio_at hu V (hd s hs)
    exact ratio_at hu V ((hv.pair s hs t ht hst).trans (hu.pair s hs t ht hst).symm)
  regular x y hx hy hdif hopp := by
    have hp : x+y ≠ 0 := fun hz => hopp (add_eq_zero_iff_eq_neg.mp hz)
    apply mul_right_cancel₀ (mul_ne_zero (hu.generic _ hp) (hu.generic _ (sub_ne_zero.mpr hdif)))
    rw [mul_mul_mul_comm, ratio_mul hu hv, ratio_mul hu hv, hv.polar x y hx hy,
      hu.polar x y hx hy]
    rw [← ratio_mul hu hv x, ← ratio_mul hu hv y]
    ring

/-- Invariance under adding generators implies constancy, with no
finiteness assumption on the generating set. -/
private theorem constant_of_steps {B : Type*} (f : A → B)
    (hgen : AddSubgroup.closure T = ⊤)
    (step : ∀ t ∈ T, ∀ x, f (x+t) = f x) (a : A) : f a = f 0 := by
  have mem : a ∈ AddSubgroup.closure T := by rw [hgen]; exact trivial
  have all : ∀ x, f (x+a) = f x := by
    refine AddSubgroup.closure_induction (p := fun y _ => ∀ x, f (x+y) = f x) ?_ ?_ ?_ ?_ mem
    · exact step
    · simp
    · intro u v _ _ hu hv x
      rw [← add_assoc, hv, hu]
    · intro u _ hu x
      simpa using (hu (x + -u)).symm
  simpa using all 0

/-- Vanishing mixed multiplicative differences in all coordinate pairs. -/
private theorem constant_of_mixed (hgen : AddSubgroup.closure T = ⊤)
    (hz : h 0 = 1) (hn : ∀ x, h x ≠ 0) (hs : ∀ s ∈ T, h s = 1)
    (hm : ∀ s ∈ T, ∀ t ∈ T, ∀ x, h (x+s+t) * h x = h (x+s) * h (x+t))
    (a : A) : h a = 1 := by
  suffices he : ∀ t ∈ T, ∀ x, h (x+t) = h x from (constant_of_steps h hgen he a).trans hz
  intro t ht x
  let d (z : A) := h (z+t) / h z
  have step : ∀ s ∈ T, ∀ z, d (z+s) = d z := by
    intro s hS z
    unfold d
    rw [div_eq_div_iff (hn _) (hn _), hm s hS t ht z, mul_comm]
  have hx := constant_of_steps d hgen step x
  unfold d at hx
  rw [zero_add, hs t ht, hz, div_one, div_eq_iff (hn _), one_mul] at hx
  exact hx

namespace QuotientLaw

/-- The exceptional arguments 0, s and -s are handled using only the
normalization of the quotient at s and 2s. -/
private theorem line (H : QuotientLaw h T) (hs : h s = 1) (hd : h (s+s) = 1)
    (x : A) : h (x+s) * h (x-s) = h x ^ 2 := by
  by_cases hs0 : s = 0
  · subst s
    rw [add_zero, sub_zero, sq]
  by_cases hx : x = 0
  · subst x
    rw [zero_add, zero_sub, H.even, H.zero, hs, one_pow, one_mul]
  by_cases hx' : x = s
  · subst x
    rw [hd, sub_self, H.zero, hs, one_pow, one_mul]
  by_cases hx'' : x = -s
  · subst x
    rw [neg_add_cancel, show -s - s = -(s+s) by abel, H.even, H.even,
      H.zero, hd, hs, one_pow, one_mul]
  rw [H.regular _ _ hx hs0 hx' hx'', hs, one_pow, mul_one]

private theorem generator_line (H : QuotientLaw h T) (hs : s ∈ T) (x : A) :
    h (x+s) * h (x-s) = h x ^ 2 :=
  H.line (H.single _ hs) (H.double _ hs) x

/-- The value at twice a pair is forced by two coordinate steps. -/
theorem double_pair (H : QuotientLaw h T) (hs : s ∈ T) (ht : t ∈ T) :
    h ((s+t)+(s+t)) = 1 := by
  have p := H.generator_line hs (s+t)
  rw [show s+t-s = t by abel, H.single _ ht, H.pair _ hs _ ht, one_pow, mul_one] at p
  have q := H.generator_line ht (s+t+s)
  rw [show s+t+s-t = s+s by abel, H.double _ hs, p, one_pow, mul_one] at q
  rwa [show (s+t)+(s+t) = s+t+s+t by abel]

/-- Three direction recurrences give the mixed law for the squares. -/
theorem mixed_square (H : QuotientLaw h T) (hs : s ∈ T) (ht : t ∈ T) (x : A) :
    h (x+s+t)^2 * h x^2 = h (x+s)^2 * h (x+t)^2 := by
  have l := H.generator_line ht (x+s+t)
  rw [add_sub_cancel_right] at l
  have d := H.line (H.pair s hs t ht) (H.double_pair hs ht) (x+t)
  rw [show x+t+(s+t) = x+s+t+t by abel, show x+t-(s+t) = x-s by abel] at d
  rw [← l, ← H.generator_line hs x, ← d]
  ring

theorem square (H : QuotientLaw h T) (hgen : AddSubgroup.closure T = ⊤) (x : A) :
    h x ^ 2 = 1 :=
  constant_of_mixed (h := fun y => h y ^ 2) hgen
    (by simp only [H.zero, one_pow]) (fun _ => pow_ne_zero _ (H.nz _))
    (fun s hs => by simp only [H.single _ hs, one_pow])
    (fun _ hs _ ht => H.mixed_square hs ht) x

theorem period (H : QuotientLaw h T) (hgen : AddSubgroup.closure T = ⊤) (x y : A) :
    h (x + 2 • y) = h x := by
  let f (z : A) := h (x + 2 • z)
  have step : ∀ s ∈ T, ∀ z, f (z+s) = f z := by
    intro s hs z
    let u := x + 2 • z
    have hl := H.generator_line hs (u+s)
    rw [add_sub_cancel_right, H.square hgen, ← H.square hgen u, sq] at hl
    apply mul_right_cancel₀ (H.nz u)
    rw [show f (z+s) = h (u+s+s) by unfold f u; congr 1; abel]
    exact hl
  simpa [f] using constant_of_steps f hgen step y

theorem sign (H : QuotientLaw h T) (hgen : AddSubgroup.closure T = ⊤) (x : A) :
    h x = 1 ∨ h x = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [H.square hgen, one_pow])

end QuotientLaw

/-- Signs can be chosen independently on parity classes except for zero,
the singletons and the pairs. -/
structure Twist (h : A → K) (T : Set A) : Prop where
  zero : h 0 = 1
  single : ∀ s ∈ T, h s = 1
  pair : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → h (s+t) = 1
  square : ∀ x, h x ^ 2 = 1
  period : ∀ x y, h (x + 2 • y) = h x

theorem QuotientLaw.twist (H : QuotientLaw h T) (hgen : AddSubgroup.closure T = ⊤) :
    Twist h T where
  zero := H.zero
  single := H.single
  pair a ha b hb _ := H.pair a ha b hb
  square := H.square hgen
  period := H.period hgen

namespace Twist

theorem neg (H : Twist h T) (x : A) : h (-x) = h x := by
  have he := H.period (-x) x
  rwa [show -x + 2 • x = x by abel, eq_comm] at he

theorem double (H : Twist h T) (x : A) : h (x+x) = 1 := by
  have he := H.period 0 x
  rwa [zero_add, two_nsmul, H.zero] at he

theorem sub (H : Twist h T) (x y : A) : h (x-y) = h (x+y) := by
  have he := H.period (x-y) y
  rwa [show x-y + 2 • y = x+y by abel, eq_comm] at he

theorem nz (H : Twist h T) (x : A) : h x ≠ 0 := by
  intro hx
  have h' := H.square x
  rw [hx, sq, zero_mul] at h'
  exact zero_ne_one h'

theorem polarized (H : Twist h T) (hu : Polarized U X T) :
    Polarized (fun x => h x * U x) X T where
  zero := by rw [hu.zero, mul_zero]
  odd x := by rw [H.neg, hu.odd, mul_neg]
  generic x hx := mul_ne_zero (H.nz _) (hu.generic _ hx)
  single s hs := by rw [H.single _ hs, hu.single _ hs, one_mul]
  pair s hs t ht he := by rw [H.pair _ hs _ ht he, hu.pair _ hs _ ht he, one_mul]
  polar x y hx hy := by
    rw [H.sub, mul_mul_mul_comm, ← sq, H.square, one_mul, hu.polar _ _ hx hy,
      mul_pow, mul_pow, H.square, H.square, one_mul, one_mul]

end Twist

/-- Classification of the ambiguity for two-point polarization, in both directions. -/
theorem classification (hu : Polarized U X T) (hgen : AddSubgroup.closure T = ⊤) (V : A → K) :
    (Polarized V X T ∧ ∀ s ∈ T, V (s+s) = U (s+s)) ↔
      ∃ h : A → K, Twist h T ∧ V = fun x => h x * U x := by
  constructor
  · rintro ⟨hv, hd⟩
    exact ⟨ratio U V, (quotient_law hu hv hd).twist hgen,
      funext fun x => (ratio_mul hu hv x).symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨hh.polarized hu, fun s _ => by simp only [hh.double, one_mul]⟩

theorem signs (hu : Polarized U X T) (hv : Polarized V X T)
    (hd : ∀ s ∈ T, V (s+s) = U (s+s)) (hgen : AddSubgroup.closure T = ⊤)
    (x : A) : V x = U x ∨ V x = -U x := by
  rw [← ratio_mul hu hv x]
  rcases (quotient_law hu hv hd).sign hgen x with h₁ | h₂
  · exact Or.inl (by rw [h₁, one_mul])
  · exact Or.inr (by rw [h₂, neg_one_mul])

theorem equal_characteristic_two (hu : Polarized U X T) (hv : Polarized V X T)
    (hd : ∀ s ∈ T, V (s+s) = U (s+s)) (hgen : AddSubgroup.closure T = ⊤)
    (h2 : (2:K) = 0) : V = U := by
  funext x
  rcases signs hu hv hd hgen x with he | he
  · exact he
  · rw [he]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])

/-- Any complete system of representatives modulo doubles suffices. -/
theorem equal_of_representatives (hu : Polarized U X T) (hv : Polarized V X T)
    (hd : ∀ s ∈ T, V (s+s) = U (s+s)) (hgen : AddSubgroup.closure T = ⊤)
    (hreps : ∀ x : A, ∃ r t, x = r + 2 • t ∧ V r = U r) : V = U := by
  funext x
  obtain ⟨r, t, rfl, he⟩ := hreps x
  rw [← ratio_mul hu hv, (quotient_law hu hv hd).period hgen, ratio_at hu V he, one_mul]

/-- This is the four-argument elliptic net identity restricted to
p = s, q = t with s,t generators and r = the shift = x. -/
def ShiftIdentity {R : Type*} [CommRing R] (U : A → R) (T : Set A) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, ∀ x,
    U (s+t+x) * U (s-t) * U (x+x) * U x +
    U (t+x+x) * U (t-x) * U (s+x) * U s +
    U (x+s+x) * U (x-s) * U (t+x) * U t = 0

/-- Four-argument Ward relation, including over truncated series rings. -/
def FullIdentity {R : Type*} [CommRing R] (U : A → R) : Prop :=
  ∀ p q r s,
    U (p+q+s) * U (p-q) * U (r+s) * U r +
    U (q+r+s) * U (q-r) * U (p+s) * U p +
    U (r+p+s) * U (r-p) * U (q+s) * U q = 0

section Reduction

variable {R S : Type*} [CommRing R] [CommRing S]

theorem FullIdentity.shift {W : A → R} (H : FullIdentity W) (T : Set A) :
    ShiftIdentity W T := fun p _ q _ z => H p q z z

theorem FullIdentity.map {W : A → R} (H : FullIdentity W) (σ : R →+* S) :
    FullIdentity (σ ∘ W) := by
  intro p q r s
  simpa only [Function.comp_apply, map_mul, map_add, map_zero] using congrArg σ (H p q r s)

/-- Ordinary coefficient truncation as a ring homomorphism into the
quotient by the first neglected power of the series variable. -/
abbrev cut (R : Type*) [CommRing R] (n : ℕ) :=
  Ideal.Quotient.mk (Ideal.span ({(PowerSeries.X : PowerSeries R) ^ (n+1)} : Set (PowerSeries R)))

theorem cut_nilpotent (t : PowerSeries R) (ht : t.constantCoeff = 0) (n : ℕ) :
    (cut R n t) ^ (n+1) = 0 := by
  rw [← map_pow, cut, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr ht) _

theorem zero_of_cuts (f : PowerSeries R) (hf : ∀ n, cut R n f = 0) : f = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  have h := hf n
  rw [cut, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff] at h
  exact h n (Nat.lt_succ_self n)

theorem FullIdentity.of_cuts {U : A → PowerSeries R}
    (hc : ∀ n, FullIdentity (cut R n ∘ U)) : FullIdentity U := by
  intro p q r s
  apply zero_of_cuts
  intro n
  simpa only [Function.comp_apply, map_mul, map_add] using hc n p q r s

end Reduction

/-- In the translated identity the second and third products acquire
the same sign. At a zero in the first product, handle each index collision
directly instead of dividing by that product. -/
theorem shifted_mixed [IsAddTorsionFree A] (hu : Polarized U X T) (hv : Polarized V X T)
    (hd : ∀ s ∈ T, V (s+s) = U (s+s)) (hgen : AddSubgroup.closure T = ⊤)
    (su : ShiftIdentity U T) (sv : ShiftIdentity V T)
    (hs : s ∈ T) (ht : t ∈ T) (x : A) :
    ratio U V (x+s+t) * ratio U V x = ratio U V (x+s) * ratio U V (x+t) := by
  have H := quotient_law hu hv hd
  have D := H.twist hgen
  by_cases he : s = t
  · subst t
    rw [show x+s+s = x + 2 • s by abel, D.period, ← sq, ← sq, D.square, D.square]
  by_cases hx : x = 0
  · subst x
    rw [zero_add, zero_add, H.zero, H.pair s hs t ht, H.single s hs, H.single t ht]
  by_cases hz : s+t+x = 0
  · have hnx : x = -(s+t) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
    rw [hnx, show -(s+t)+s+t = 0 by abel, show -(s+t)+s = -t by abel,
      show -(s+t)+t = -s by abel, H.zero, H.even, H.even, H.even,
      H.pair s hs t ht, H.single s hs, H.single t ht]
  have hxx : x+x ≠ 0 := by
    rw [← two_nsmul]
    exact (nsmul_eq_zero_iff_right (by decide : 2 ≠ (0:ℕ))).not.mpr hx
  have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero (hu.generic _ hz)
    (hu.generic _ (sub_ne_zero.mpr he))) (hu.generic _ hxx)) (hu.generic _ hx)
  have hst : ratio U V (s+t+x) = ratio U V (x+s+t) := by
    rw [show s+t+x = x+s+t by abel]
  have ht₁ : ratio U V (t+x+x) = 1 := by
    rw [show t+x+x = t + 2 • x by abel, D.period, H.single t ht]
  have hs₁ : ratio U V (x+s+x) = 1 := by
    rw [show x+s+x = s + 2 • x by abel, D.period, H.single s hs]
  have heq := sv s hs t ht x
  simp only [← ratio_mul hu hv] at heq
  rw [hst, D.sub s t, H.pair s hs t ht, D.double, ht₁,
    D.sub t x, show ratio U V (t+x) = ratio U V (x+t) by rw [add_comm],
    show ratio U V (s+x) = ratio U V (x+s) by rw [add_comm], H.single s hs,
    hs₁, D.sub x s, H.single t ht] at heq
  apply mul_right_cancel₀ hne
  linear_combination heq - ratio U V (x+s) * ratio U V (x+t) * su s hs t ht x

/-- Equality from the restricted Riemann relations, without specialization. -/
theorem equal_of_shift [IsAddTorsionFree A] (hu : Polarized U X T) (hv : Polarized V X T)
    (hd : ∀ s ∈ T, V (s+s) = U (s+s)) (hgen : AddSubgroup.closure T = ⊤)
    (su : ShiftIdentity U T) (sv : ShiftIdentity V T) : V = U := by
  have H := quotient_law hu hv hd
  have hm := constant_of_mixed hgen H.zero H.nz H.single
    (fun _ hs _ ht => shifted_mixed hu hv hd hgen su sv hs ht)
  funext x
  rw [← ratio_mul hu hv x, hm, one_mul]

/-- Generic-field comparison after checking the four-argument relation
modulo every power of the series variable. -/
theorem equal_of_all_cuts [IsAddTorsionFree A] {R : Type*} [CommRing R]
    {D F : A → PowerSeries R}
    (τ : PowerSeries R →+* K) (hinj : Function.Injective τ)
    (hgen : AddSubgroup.closure T = ⊤)
    (hu : Polarized (τ ∘ D) X T) (hv : Polarized (τ ∘ F) X T)
    (hd : ∀ s ∈ T, F (s+s) = D (s+s))
    (hD : ∀ n, FullIdentity (cut R n ∘ D)) (hF : ∀ n, FullIdentity (cut R n ∘ F)) :
    F = D := by
  have he := equal_of_shift hu hv (fun s hs => congrArg τ (hd s hs)) hgen
    (((FullIdentity.of_cuts hD).map τ).shift T) (((FullIdentity.of_cuts hF).map τ).shift T)
  funext z
  exact hinj (congrFun he z)

section Lattice

variable {ι : Type*} [DecidableEq ι]

abbrev Lattice (ι : Type*) := ι → ℤ

def axis (i : ι) : Lattice ι := Pi.single i 1

def axes (ι : Type*) [DecidableEq ι] : Set (Lattice ι) := Set.range axis

def Boolean (v : Lattice ι) : Prop := ∀ i, v i = 0 ∨ v i = 1

def bits (v : Lattice ι) : Lattice ι := fun i => v i % 2

omit [DecidableEq ι] in
theorem bits_boolean (v : Lattice ι) : Boolean (bits v) :=
  fun i => by unfold bits; omega

omit [DecidableEq ι] in
theorem split_bits (v : Lattice ι) :
    v = bits v + 2 • (fun i => v i / 2) := by
  funext i
  simp only [bits, Pi.add_apply, two_nsmul]
  omega

variable [Fintype ι]

theorem axes_generate : AddSubgroup.closure (axes ι) = ⊤ := by
  let L := AddSubgroup.closure (axes ι)
  apply top_unique
  intro v _
  have part (s : Finset ι) : (fun i => if i ∈ s then v i else 0) ∈ L := by
    induction s using Finset.induction_on with
    | empty => simp; exact L.zero_mem
    | @insert j s hj ih =>
      have mem : axis j ∈ L := AddSubgroup.subset_closure (show axis j ∈ axes ι from ⟨j,rfl⟩)
      have hid : (fun i => if i ∈ insert j s then v i else 0) =
          v j • axis j + (fun i => if i ∈ s then v i else 0) := by
        funext i
        by_cases h : i = j
        · subst i
          simp [axis, hj]
        · simp [axis, h]
      rw [hid]
      exact L.add_mem (L.zsmul_mem mem (v j)) ih
  simpa [L] using part Finset.univ

variable {U₀ V₀ X₀ : Lattice ι → K}

theorem equal_of_boolean (hu : Polarized U₀ X₀ (axes ι)) (hv : Polarized V₀ X₀ (axes ι))
    (hd : ∀ i, V₀ (axis i + axis i) = U₀ (axis i + axis i))
    (ht : ∀ r, Boolean r → r ≠ 0 → V₀ r = U₀ r) : V₀ = U₀ := by
  apply equal_of_representatives hu hv (by rintro _ ⟨i,rfl⟩; exact hd i) axes_generate
  intro v
  refine ⟨bits v, _, split_bits v, ?_⟩
  by_cases h0 : bits v = 0
  · rw [h0, hv.zero, hu.zero]
  exact ht _ (bits_boolean _) h0

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]

/-- A common nonzero value of two lifts in a second characteristic
different from two rules out the negative choice in the generic field. -/
private theorem lift_sign {z w : K} (hsgn : w = z ∨ w = -z)
    {τ : R →+* K} (hinj : Function.Injective τ)
    {σ : R →+* S} (h2 : (2:S) ≠ 0)
    {a b : R} (ha : τ a = z) (hb : τ b = w)
    (hval : σ a = σ b) (hnz : σ a ≠ 0) : w = z := by
  rcases hsgn with h₁ | h₂
  · exact h₁
  · have e : b = -a := hinj (by rw [map_neg, ha, hb, h₂])
    rw [e, map_neg] at hval
    exact (mul_ne_zero h2 hnz (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hval)).elim

/-- It suffices to lift the two entries individually on nonzero Boolean
vectors. One never needs to specialize a quotient of series. -/
theorem equal_of_residues (hu : Polarized U₀ X₀ (axes ι)) (hv : Polarized V₀ X₀ (axes ι))
    (hd : ∀ i, V₀ (axis i + axis i) = U₀ (axis i + axis i))
    (τ : R →+* K) (hinj : Function.Injective τ) (σ : R →+* S)
    (h2 : (2:S) ≠ 0)
    (test : ∀ r, Boolean r → r ≠ 0 → ∃ a b : R,
      τ a = U₀ r ∧ τ b = V₀ r ∧ σ a = σ b ∧ σ a ≠ 0) :
    V₀ = U₀ := by
  apply equal_of_boolean hu hv hd
  intro r hr hn
  obtain ⟨a, b, ha, hb, he, hz⟩ := test r hr hn
  exact lift_sign (signs hu hv (by rintro _ ⟨i,rfl⟩; exact hd i) axes_generate r)
    hinj h2 ha hb he hz

/-- In the common-ring version the answer is equality in that ring. -/
theorem equal_of_constant_terms {D F : Lattice ι → R}
    (τ : R →+* K) (hinj : Function.Injective τ) (σ : R →+* S) (h2 : (2:S) ≠ 0)
    (hu : Polarized (τ ∘ D) X₀ (axes ι)) (hv : Polarized (τ ∘ F) X₀ (axes ι))
    (hd : ∀ i, F (axis i + axis i) = D (axis i + axis i))
    (test : ∀ r, Boolean r → r ≠ 0 → σ (D r) = σ (F r) ∧ σ (D r) ≠ 0) :
    F = D := by
  have hf : τ ∘ F = τ ∘ D := equal_of_residues hu hv (fun i => congrArg τ (hd i)) τ hinj σ h2
    (fun r hr hn => ⟨D r, F r, rfl, rfl, test r hr hn⟩)
  funext x
  exact hinj (congrFun hf x)

/-- A version directly over power series, using the canonical embedding
into the fraction field and evaluation at the origin of the series. -/
theorem equal_series [IsDomain R] {D F : Lattice ι → PowerSeries R}
    {Z : Lattice ι → FractionRing (PowerSeries R)} (h2 : (2 : R) ≠ 0)
    (hu : Polarized (algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) ∘ D) Z (axes ι))
    (hv : Polarized (algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) ∘ F) Z (axes ι))
    (hd : ∀ i, F (axis i + axis i) = D (axis i + axis i))
    (test : ∀ r, Boolean r → r ≠ 0 →
      (D r).constantCoeff = (F r).constantCoeff ∧ (D r).constantCoeff ≠ 0) :
    F = D :=
  equal_of_constant_terms _ (IsFractionRing.injective _ _) PowerSeries.constantCoeff
    h2 hu hv hd test

end Lattice

section Ambiguity

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem bits_fixed {v : Lattice ι} (hb : Boolean v) : bits v = v := by
  funext i
  rcases hb i with hi | hi <;> simp [bits, hi]

omit [DecidableEq ι] in
theorem bits_period (x y : Lattice ι) : bits (x + 2 • y) = bits x := by
  funext i
  simp only [bits, two_nsmul, Pi.add_apply]
  omega

theorem axis_boolean (i : ι) : Boolean (axis i) := by
  intro j
  by_cases h : j = i
  · subst j
    simp [axis]
  · simp [axis, h]

theorem pair_boolean (i j : ι) (h : i ≠ j) : Boolean (axis i + axis j) := by
  intro k
  by_cases hi : k = i
  · subst k
    simp [axis, h]
  by_cases hj : k = j
  · subst k
    simp [axis, hi]
  · simp [axis, hi, hj]

/-- Negate exactly those parity classes belonging to C. -/
def paritySign (K : Type*) [Field K] (C : Set (Lattice ι)) (x : Lattice ι) : K :=
  if bits x ∈ C then -1 else 1

theorem arbitrary_choices (K : Type*) [Field K] (C : Set (Lattice ι))
    (hz : 0 ∉ C) (hs : ∀ i, axis i ∉ C)
    (hp : ∀ i j, i ≠ j → axis i + axis j ∉ C) :
    Twist (paritySign K C) (axes ι) where
  zero := by
    have h0 : Boolean (0 : Lattice ι) := fun _ => Or.inl rfl
    rw [paritySign, bits_fixed h0, if_neg hz]
  single := by
    rintro _ ⟨i, rfl⟩
    rw [paritySign, bits_fixed (axis_boolean i), if_neg (hs i)]
  pair := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have hij : i ≠ j := fun he => h (congrArg axis he)
    rw [paritySign, bits_fixed (pair_boolean i j hij), if_neg (hp i j hij)]
  square x := by
    unfold paritySign
    split <;> simp
  period x y := by rw [paritySign, paritySign, bits_period]

/-- Omitting even a single unnormalized Boolean class leaves a sign free
over fields of characteristic different from two. -/
theorem one_free_class {D Z : Lattice ι → K} (hu : Polarized D Z (axes ι)) (h2 : (2:K) ≠ 0)
    {r : Lattice ι} (hr : Boolean r) (hn : r ≠ 0)
    (hs : ∀ i, axis i ≠ r) (hp : ∀ i j, i ≠ j → axis i + axis j ≠ r) :
    ∃ F : Lattice ι → K, Polarized F Z (axes ι) ∧
      (∀ v, F (v+v) = D (v+v)) ∧
      (∀ v, bits v ≠ r → F v = D v) ∧ F r ≠ D r := by
  let h := paritySign K ({r} : Set (Lattice ι))
  have hh : Twist h (axes ι) :=
    arbitrary_choices K {r} (by simpa using hn.symm)
      (fun i => by simpa using hs i) (fun i j hij => by simpa using hp i j hij)
  refine ⟨fun v => h v * D v, hh.polarized hu, ?_, ?_, ?_⟩
  · intro v
    simp only [hh.double, one_mul]
  · intro v hv
    simp [h, paritySign, hv]
  · have hm : h r = -1 := by simp [h, paritySign, bits_fixed hr]
    simp only [hm, neg_one_mul]
    intro he
    exact mul_ne_zero h2 (hu.generic r hn) (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp he)

private theorem outside_pair (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

/-- In rank three this is the twist by the sign of the parity product of
the three coordinates. It preserves even the values at every doubled index. -/
theorem rank_three_obstruction {D Z : Lattice (Fin 3) → K}
    (hu : Polarized D Z (axes (Fin 3))) (h2 : (2:K) ≠ 0) :
    ∃ F : Lattice (Fin 3) → K, Polarized F Z (axes (Fin 3)) ∧
      (∀ v, F (v+v) = D (v+v)) ∧
      (∀ v, bits v ≠ (fun _ => 1) → F v = D v) ∧ F (fun _ => 1) ≠ D (fun _ => 1) := by
  apply one_free_class hu h2 (fun _ => Or.inr rfl)
  · intro h
    have he := congrFun h 0
    exact one_ne_zero he
  · intro i h
    obtain ⟨k, hi, _⟩ := outside_pair i i
    have he := congrFun h k
    simp [axis, hi] at he
  · intro i j _ h
    obtain ⟨k, hi, hj⟩ := outside_pair i j
    have he := congrFun h k
    simp [axis, hi, hj] at he

end Ambiguity

#print axioms quotient_law
#print axioms QuotientLaw.square
#print axioms QuotientLaw.period
#print axioms classification
#print axioms equal_characteristic_two
#print axioms equal_of_representatives
#print axioms FullIdentity.map
#print axioms cut_nilpotent
#print axioms FullIdentity.of_cuts
#print axioms shifted_mixed
#print axioms equal_of_shift
#print axioms equal_of_all_cuts
#print axioms axes_generate
#print axioms equal_of_boolean
#print axioms equal_of_residues
#print axioms equal_of_constant_terms
#print axioms equal_series
#print axioms arbitrary_choices
#print axioms one_free_class
#print axioms rank_three_obstruction

end ECIdentity.Uniqueness
end
