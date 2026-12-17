import ECSolve.PaperSphereCRT
namespace ECSolve.FineDigits.SphereCRT
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {A g m Y d a : ℕ}

open Polynomial
def row (ℓ : ℕ) (v : ZMod ℓ → ZMod ℓ) : Vector (ZMod ℓ) (ℓ-1) :=
  Vector.ofFn fun i => v ((i.val+1 : ℕ) : ZMod ℓ)

def extract (ℓ : ℕ) (b : Vector (ZMod ℓ) (ℓ-1)) (i : ℕ) : ZMod ℓ :=
  -∑ j : Fin (ℓ-1), ((j.val+1 : ℕ) : ZMod ℓ)^(ℓ-1-i) * b[j.val]

theorem extract_eq {ℓ : ℕ} [Fact ℓ.Prime] (P : ℤ[X]) (v : ZMod ℓ → ZMod ℓ)
    (hv : ∀ x, v x = (P.map (Int.castRingHom (ZMod ℓ))).eval x)
    (hd : P.natDegree < ℓ-1) {i : ℕ} (hi : i < ℓ-1) :
    extract ℓ (row ℓ v) i = (P.coeff i : ZMod ℓ) := by
  change _ = (Int.castRingHom (ZMod ℓ)) _
  rw [← coeff_map,Scalar.extract _ (natDegree_map_le.trans_lt hd) hi,← Fin.sum_univ_eq_sum_range]
  simp [extract,row,hv]

variable (d H : ℕ) (v : ∀ ℓ, ZMod ℓ → ZMod ℓ)

def cache : Vector (ℕ → ℕ) (Scalar.scanLimit d H + 1) :=
  Vector.ofFn fun i =>
    let ℓ := i.val
    if ℓ ∈ Scalar.primes d H then
      let values := row ℓ (v ℓ)
      fun k => (extract ℓ values k).val
    else fun _ => 0

def lookup (t : Vector (ℕ → ℕ) (Scalar.scanLimit d H + 1)) (ℓ i : ℕ) : ZMod ℓ :=
  if h : ℓ < Scalar.scanLimit d H+1 then (t[ℓ] i : ℕ) else 0

theorem lookup_eq (ℓ : ℕ) (h : ℓ ∈ Scalar.primes d H) (i : ℕ) :
    lookup d H (cache d H v) ℓ i = extract ℓ (row ℓ (v ℓ)) i := by
  have hl := (Scalar.primes_spec h).2.2
  let : Fact ℓ.Prime := ⟨(Scalar.primes_spec h).1⟩
  simp [lookup,cache,Nat.lt_succ_of_le hl,h]

def compute : ℕ → ℤ :=
  let t := cache d H v
  fun i => if i ≤ d then Scalar.reconstruct (Scalar.primes d H)
    (fun ℓ => lookup d H t ℓ i) else 0

theorem compute_eq (P : ℤ[X]) (hd : P.natDegree ≤ d) (hb : Reassembly.size P ≤ 2^H)
    (hv : ∀ ℓ ∈ Scalar.primes d H, ∀ x, v ℓ x = (P.map (Int.castRingHom (ZMod ℓ))).eval x)
    (i : ℕ) :
    compute d H v i = (Teich.interpolate d (Scalar.primes d H) v).coeff i := by
  rw [Signed.interpolate_poly _ _ _ (fun _ h => (Scalar.primes_spec h).1)
    (Scalar.primes_count _ _) (fun _ h => by have := (Scalar.primes_spec h).2.1; omega) hd hb hv,
    compute]
  dsimp only
  split
  next hi =>
    refine Scalar.reconstruct_eq _ hb i fun ℓ h => ?_
    obtain ⟨hp,hℓ,_⟩ := Scalar.primes_spec h
    let : Fact ℓ.Prime := ⟨hp⟩
    rw [lookup_eq _ _ _ _ h]
    exact extract_eq P _ (hv ℓ h) (hd.trans_lt hℓ) (hi.trans_lt hℓ)
  next hi => exact (coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))).symm

end ECSolve.FineDigits.SphereCRT
