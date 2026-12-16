import ECSolve.PaperFiniteDecode
import ECSolve.ScalarEncoding

/-! Lift the signed node after compression of large exponents (§6.1).
Each exponent is shifted by the same amount on both sides of a difference.
Undo this common shift once in the target field after integer CRT recovery
and exact shell division. This avoids taking inverses in the auxiliary
rings and never divides by the shell denominator in the target field. -/
namespace ECSolve.ShortBox.Lifted.Signed
open ECIdentity Reassembly Finset Polynomial
variable {X I K : Type} [Field K] {A : ℕ}
variable (E : Encoding K) (s : Finset X) (r : Finset I) (b : I → K)
  (q : X → I → ℤ) (J : I → ℕ) (sign : X → ℤ)

noncomputable def term (x : X) : ℤ[X] :=
  (sign x:ℤ[X]) * ∏ i ∈ r, E.poly (b i) ^ shifted q J x i

def total := 2 * ∑ i ∈ r, J i

theorem eval_term (hb : ∀ i ∈ r, b i ≠ 0) (x : X)
    (hx : ∀ i ∈ r, |q x i| ≤ (J i:ℤ)) :
    E.atRoot (term E r b q J sign x) =
      ((sign x:K) * ∏ i ∈ r, b i ^ q x i) * ∏ i ∈ r, b i ^ J i := by
  simp only [term,map_mul,map_intCast,map_prod,map_pow,Encoding.atRoot_poly]
  rw [mul_assoc,← prod_mul_distrib]
  refine congrArg ((sign x:K) * ·) (prod_congr rfl fun i hi => ?_)
  have h := (abs_le.mp (hx i hi)).1
  rw [shifted,← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_add₀ (hb i hi),zpow_natCast]

theorem degree_bound (hq : ∀ x ∈ s, ∀ i ∈ r, |q x i| ≤ (J i:ℤ)) :
    (∑ x ∈ s, term E r b q J sign x).natDegree ≤ total r J * (E.m-1) := by
  apply natDegree_sum_le_of_forall_le
  intro x hx
  unfold term
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  exact prod_degree r (shifted q J x) (E.poly ∘ b)
    (fun _ _ => E.poly_degree _) (shift_sum hq x hx)

noncomputable def expanded (P : Plan A X) :=
  ∑ x ∈ s, expand P x (term E r b q J sign x)

theorem size_bound (P : Plan A X) (hq : ∀ x ∈ s, ∀ i ∈ r, |q x i| ≤ (J i:ℤ))
    (hs : ∀ x ∈ s, (sign x).natAbs ≤ 1) :
    size (expanded E s r b q J sign P) ≤
      factor P * s.card * (1+E.m*E.p)^total r J := by
  unfold expanded
  simp_rw [expand_eq]
  rw [← mul_sum,mul_assoc]
  apply (size_mul _ _).trans
  rw [← monomial_zero_left,size_monomial,Int.natAbs_natCast]
  apply Nat.mul_le_mul_left
  apply (size_sum _ _).trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  unfold term
  refine (size_mul _ _).trans ?_
  rw [size_int]
  refine (Nat.mul_le_mul_right _ (hs x hx)).trans ?_
  rw [one_mul]
  exact prod_growth (by omega) r (shifted q J x) (E.poly ∘ b)
    (fun _ _ => (E.poly_size _).trans (Nat.le_add_left _ _)) (shift_sum hq x hx)

variable (P : Plan A X) (S : Finset ℕ) (R : ∀ ℓ : ℕ, (ZMod ℓ)[X])

def bits (E : Encoding K) (s : Finset X) (r : Finset I) (J : I → ℕ) (P : Plan A X) :=
  Nat.clog 2 (factor P) + Nat.clog 2 s.card + Nat.clog 2 (1+E.m*E.p) * total r J

theorem read_coeff (hq : ∀ x ∈ s, ∀ i ∈ r, |q x i| ≤ (J i:ℤ))
    (hs : ∀ x ∈ s, (sign x).natAbs ≤ 1)
    (hS : ∀ ℓ ∈ S, ℓ.Prime) (hc : bits E s r J P + 4 ≤ S.card)
    (hR : ∀ ℓ ∈ S, R ℓ = (expanded E s r b q J sign P).map (Int.castRingHom (ZMod ℓ)))
    (j : ℕ) : readCoeff ℤ S R j = (expanded E s r b q J sign P).coeff j := by
  have hsize : size (expanded E s r b q J sign P) ≤ 2^bits E s r J P := by
    refine (size_bound E s r b q J sign P hq hs).trans ?_
    rw [bits,pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
      (Nat.le_pow_clog (by decide) _)) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have hh := ShortCRT.recover_in_ring ℤ hS (fun ℓ => (R ℓ).coeff j)
    ((expanded E s r b q J sign P).coeff j)
    (by intro ℓ hℓ; rw [hR ℓ hℓ,coeff_map]; rfl) (prime_budget hS hc hsize j)
  simpa only [readCoeff,Int.cast_id] using hh

def recover (E : Encoding K) (r : Finset I) (b : I → K) (J : I → ℕ)
    (P : Plan A X) (S : Finset ℕ) (R : ∀ ℓ : ℕ, (ZMod ℓ)[X]) :=
  readNode E.α (factor P) (total r J * (E.m-1)+1) (readCoeff ℤ S R) /
    ∏ i ∈ r, b i ^ J i

theorem recover_correct [CharP K E.p]
    (hb : ∀ i ∈ r, b i ≠ 0)
    (hq : ∀ x ∈ s, ∀ i ∈ r, |q x i| ≤ (J i:ℤ))
    (hs : ∀ x ∈ s, (sign x).natAbs ≤ 1)
    (hS : ∀ ℓ ∈ S, ℓ.Prime) (hc : bits E s r J P + 4 ≤ S.card)
    (hR : ∀ ℓ ∈ S, R ℓ = (expanded E s r b q J sign P).map (Int.castRingHom (ZMod ℓ))) :
    recover E r b J P S R = ∑ x ∈ s, (sign x:K) * ∏ i ∈ r, b i ^ q x i := by
  unfold recover
  rw [readNode_correct (p := E.p) P s (term E r b q J sign) E.α _ _
    (Nat.lt_succ_of_le (degree_bound E s r b q J sign hq))
    (fun j _ => by rw [read_coeff E s r b q J sign P S R hq hs hS hc hR j]; exact Int.ModEq.refl _)]
  rw [div_eq_iff (prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hb i hi)),sum_mul]
  exact sum_congr rfl fun x hx => eval_term E r b q J sign hb x (hq x hx)

theorem presentation_correct (B : Primary.Presentation) (b : I → B.K)
    (hb : ∀ i ∈ r, b i ≠ 0)
    (hq : ∀ x ∈ s, ∀ i ∈ r, |q x i| ≤ (J i:ℤ))
    (hs : ∀ x ∈ s, (sign x).natAbs ≤ 1)
    (hS : ∀ ℓ ∈ S, ℓ.Prime) (hc : bits (Scalar.encoding B) s r J P + 4 ≤ S.card)
    (hR : ∀ ℓ ∈ S, R ℓ = (expanded (Scalar.encoding B) s r b q J sign P).map
      (Int.castRingHom (ZMod ℓ))) :
    recover (Scalar.encoding B) r b J P S R =
      ∑ x ∈ s, (sign x:B.K) * ∏ i ∈ r, b i ^ q x i := by
  have : CharP B.K (Scalar.encoding B).p := inferInstanceAs (CharP B.K B.p)
  exact recover_correct _ s r b q J sign P S R hb hq hs hS hc hR

end ECSolve.ShortBox.Lifted.Signed
