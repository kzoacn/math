import ECSolve.PaperSignedSamples
import ECSolve.ScalarCRT

/-! Explicit trial-division scan for the signed CRT reader.
The cutoff exceeds the interpolation degree and excludes two. All residues
are used, including roots of the digit polynomials. -/
namespace ECSolve.ShortBox.Lifted.Signed
open ECIdentity Reassembly Finset
variable {X I K : Type} [Field K] {A : ℕ}

def threshold (E : Encoding K) (r : Finset I) (J : I → ℕ) :=
  total r J * (E.m-1) + 1

def scan (E : Encoding K) (s : Finset X) (r : Finset I) (J : I → ℕ) (P : Plan A X) :=
  Scalar.primes (threshold E r J) (bits E s r J P)

def budget (E : Encoding K) (s : Finset X) (r : Finset I) (J : I → ℕ) (P : Plan A X) :=
  threshold E r J + 2 + (bits E s r J P + 4)

variable (E : Encoding K) (s : Finset X) (r : Finset I) (J : I → ℕ) (P : Plan A X)

theorem scan_spec {ℓ : ℕ} (h : ℓ ∈ scan E s r J P) :
    ℓ.Prime ∧ 2 < ℓ ∧ total r J * (E.m-1) < ℓ ∧
      ℓ ≤ 16 * budget E s r J P * (1 + Nat.clog 2 (budget E s r J P)) := by
  obtain ⟨hp,hd,hu⟩ := Scalar.primes_spec h
  unfold threshold at hd
  exact ⟨hp,by omega,by omega,hu⟩

theorem scan_card :
    bits E s r J P + 4 ≤ (scan E s r J P).card ∧
    (scan E s r J P).card ≤ PrimeSupply.limit (budget E s r J P) + 1 :=
  ⟨Scalar.primes_count _ _,Scalar.primes_upper _ _⟩

theorem sample_count :
    ∑ ℓ ∈ scan E s r J P, ℓ ≤
      (PrimeSupply.limit (budget E s r J P) + 1) * PrimeSupply.limit (budget E s r J P) := by
  refine le_trans (b := ∑ _ ∈ scan E s r J P, PrimeSupply.limit (budget E s r J P)) ?_ ?_
  · exact sum_le_sum fun _ h => (scan_spec E s r J P h).2.2.2
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (scan_card E s r J P).2

noncomputable def runScan (b : I → K) (v : ∀ ℓ : ℕ, ZMod ℓ → ZMod ℓ) :=
  recover E r b J P (scan E s r J P) (fun ℓ => residues ℓ (v ℓ))

theorem scan_correct [CharP K E.p] (b : I → K) (q : X → I → ℤ) (sign : X → ℤ)
    (v : ∀ ℓ : ℕ, ZMod ℓ → ZMod ℓ)
    (hb : ∀ i ∈ r, b i ≠ 0)
    (hq : ∀ x ∈ s, ∀ i ∈ r, |q x i| ≤ (J i:ℤ))
    (hs : ∀ x ∈ s, (sign x).natAbs ≤ 1)
    (hv : ∀ ℓ ∈ scan E s r J P, ∀ t, v ℓ t = sample E s r b q J sign P t) :
    runScan E s r J P b v = ∑ x ∈ s, (sign x:K) * ∏ i ∈ r, b i ^ q x i :=
  from_samples E s r b q J sign P _ v hb hq hs
    (fun _ h => (scan_spec E s r J P h).1) (scan_card E s r J P).1
    (fun _ h => (scan_spec E s r J P h).2.2.1) hv

end ECSolve.ShortBox.Lifted.Signed
