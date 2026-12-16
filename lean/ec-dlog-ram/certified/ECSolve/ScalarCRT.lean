import ECSolve.ScalarSelector
import ECIdentity.PrimeSupply

/-!
# A bounded prime scan and exact signed reconstruction

The scan uses trial division and accepts every prime above the degree
threshold in the indicated interval. No factorization or compatible
embedding across different characteristics is required.
-/

namespace ECSolve.Scalar

open Finset ECIdentity Reassembly

variable {K σ β : Type*} [Field K] {d L H ℓ : ℕ}

def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (List.range n).all fun j => !decide (n % j = 0) || decide (j = 1)

theorem primeTest_iff (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.prime_def_lt,
    Nat.dvd_iff_mod_eq_zero, ← imp_iff_not_or]

def scanLimit (D A : ℕ) := PrimeSupply.limit (D+1+1+(A+4))

def primeList (D A : ℕ) := (List.range (scanLimit D A + 1)).filter fun n =>
  decide (D+1 < n) && primeTest n

def primes (D A : ℕ) := (primeList D A).toFinset

theorem primeList_nodup (D A : ℕ) : (primeList D A).Nodup :=
  List.nodup_range.filter _

theorem primes_eq (D A : ℕ) : primes D A = PrimeSupply.candidates (D+1) (A+4) ∅ := by
  ext n
  simp only [primes, primeList, List.mem_toFinset, List.mem_filter, List.mem_range, scanLimit,
    Bool.and_eq_true, decide_eq_true_eq, primeTest_iff, PrimeSupply.candidates, card_empty,
    Nat.add_zero, mem_sdiff, PrimeSupply.mem_primes, mem_union, mem_range, notMem_empty,
    or_false]
  rw [show D + 1 + 1 = D + 2 by omega]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨by omega,h₃⟩,by omega⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨by omega,by omega,h₂⟩

theorem primes_count (D A : ℕ) : A+4 ≤ (primes D A).card := by
  rw [primes_eq]
  exact PrimeSupply.candidates_card _ _ _

theorem primes_upper (D A : ℕ) : (primes D A).card ≤ scanLimit D A + 1 := by
  rw [primes, List.toFinset_card_of_nodup (primeList_nodup _ _)]
  exact (List.length_filter_le _ _).trans (List.length_range.le)

theorem primes_spec {D A : ℕ} (h : ℓ ∈ primes D A) :
    ℓ.Prime ∧ D < ℓ-1 ∧ ℓ ≤ scanLimit D A := by
  simp only [primes, primeList, List.mem_toFinset, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, primeTest_iff] at h
  exact ⟨h.2.2, by omega, by omega⟩

def reconstruct (S : Finset ℕ) (r : ∀ ℓ : ℕ, ZMod ℓ) : ℤ :=
  let u := ShortCRT.digit S r
  (∑ ℓ ∈ S, (u ℓ : ℤ) * ShortCRT.cofactor S ℓ) -
    (ShortCRT.carry S u : ℤ) * ShortCRT.modulus S

theorem reconstruct_eq {D A : ℕ} (r : ∀ ℓ : ℕ, ZMod ℓ) {p : Polynomial ℤ}
    (hs : size p ≤ 2^A) (i : ℕ)
    (hr : ∀ ℓ ∈ primes D A, r ℓ = (p.coeff i : ZMod ℓ)) :
    reconstruct (primes D A) r = p.coeff i := by
  have hp : ∀ ℓ ∈ primes D A, ℓ.Prime := fun _ h => (primes_spec h).1
  exact ShortCRT.recover_signed hp r _ hr (prime_budget hp (primes_count D A) hs i)

namespace Domain

variable (B : Domain σ d) [Fintype β]

def ordinary (run : Solver) (E : Encoding K) (H L : ℕ) (b : β → K)
    (p : β → (σ → ℤ) → ℤ) : K :=
  let D := degree E H
  let S := primes D (heightBits E d H L)
  ∑ i ∈ range (D+1), (reconstruct S (B.residue run E L b p i) : K) * E.α^i

variable [Fintype σ] [DecidableEq σ]

theorem ordinary_correct {run : Solver} (hv : Valid run)
    (E : Encoding K) (b : β → K) {p : β → (σ → ℤ) → ℤ}
    (hp : ∀ i, B.Quadratic (p i)) (hn : ∀ z ∈ B.box, ∀ i, 0 < p i z)
    (he : ∀ z ∈ B.box, ∑ i, (p i z).toNat ≤ H) (hw : ∀ i, B.len i ≤ L) :
    B.ordinary run E H L b p = Flatten.Node B.box b p := by
  rw [← B.lift_target E b p, Encoding.atRoot, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (B.lift_degree E b he))]
  refine sum_congr rfl fun i hi => ?_
  have h := B.lift_size E b he hw
  have hr (ℓ : ℕ) (hℓ : ℓ ∈ primes (degree E H) (heightBits E d H L)) :
      B.residue run E L b p i ℓ = ((B.liftSum E b p).coeff i : ZMod ℓ) := by
    haveI : Fact ℓ.Prime := ⟨(primes_spec hℓ).1⟩
    exact B.residue_correct hv E b hp hn he hw (primes_spec hℓ).2.1
      (Nat.le_of_lt_succ (mem_range.mp hi))
  exact congrArg (fun a : ℤ => (a : K) * E.α^i) (reconstruct_eq _ h i hr)

end Domain
end ECSolve.Scalar
