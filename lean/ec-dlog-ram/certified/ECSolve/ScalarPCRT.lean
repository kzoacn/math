import ECSolve.ScalarPPrimes

/-!
# A binary program for signed CRT

The same deterministically scanned list supplies the product, every
cofactor and the correction term. The sole interface to the input
residues is evaluated on members of that list.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT ECIdentity.ShortCRT

variable {I : Type} {X : I → Tree} {ps : I → List ℕ} {n D A : I → ℕ}

theorem modulus_bits (h : P X ps) (hs : ∀ i, (ps i).Nodup) :
    P X (fun i => modulus (ps i).toFinset) := by
  refine (list_nprod h).congr fun i => ?_
  rw [modulus, List.prod_toFinset _ (hs i)]
  simp

theorem cofactor_bits (h : P X ps) (hs : ∀ i, (ps i).Nodup) (hn : P X n) :
    P X (fun i => cofactor (ps i).toFinset (n i)) := by
  let q (i : I) (m : ℕ) := !decide (m = n i)
  have hp : P X (fun i => (ps i).filter (q i)) := by
    refine h.filter ?_
    intro J Y ι s j _ hj
    exact (hj.eq (hn.pull s)).bnot
  refine (modulus_bits hp (fun i => (hs i).filter _)).congr fun i => ?_
  have he : ((ps i).filter (q i)).toFinset = (ps i).toFinset.erase (n i) := by
    ext j
    simp [q, and_comm]
  rw [he]
  rfl

theorem scale_bits (h : P X ps) (hs : ∀ i, (ps i).Nodup) :
    P X (fun i => scale (ps i).toFinset) := by
  have hc : P X (fun i => (ps i).toFinset.card) :=
    h.length.congr fun i => (List.toFinset_card_of_nodup (hs i)).symm
  have hd := (P.const X 8).nmul hc
  exact (P.const X 2).npow hd.clog_two hd.small_clog_two

theorem carry_bits {u : I → ℕ → ℕ} (h : P X ps) (hs : ∀ i, (ps i).Nodup)
    (hu : PFOnList X ps u) : P X (fun i => carry (ps i).toFinset (u i)) := by
  have hd := scale_bits h hs
  have ha : P X (fun i => accumulator (ps i).toFinset (u i) (scale (ps i).toFinset)) := by
    let f (i : I) (m : ℕ) := scale (ps i).toFinset * u i m / m
    have hm : P X (fun i => (ps i).map (f i)) := by
      refine h.map ?_
      intro J Y ι s j hj hval
      exact ((hd.pull s).nmul (hu s hj hval)).ndiv hval
    refine (list_nsum hm).congr fun i => ?_
    rw [accumulator, List.sum_toFinset _ (hs i)]
  exact (((P.const X 2).nmul ha).nadd hd).ndiv ((P.const X 2).nmul hd)

def PResidue (X : I → Tree) (D A : I → ℕ) (r : ∀ _ : I, ∀ ℓ : ℕ, ZMod ℓ) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {ι : J → I}, Sub X Y ι →
    ∀ {ℓ : J → ℕ}, P Y ℓ → (∀ j, ℓ j ∈ primes (D (ι j)) (A (ι j))) →
      P Y (fun j => r (ι j) (ℓ j))

theorem reconstruct_bits (hD : P X D) (hA : P X A) (hs : Small X D) (ht : Small X A)
    {r : ∀ _ : I, ∀ ℓ : ℕ, ZMod ℓ} (hr : PResidue X D A r) :
    P X (fun i => reconstruct (primes (D i) (A i)) (r i)) := by
  let ls (i : I) := primeList (D i) (A i)
  let u (i : I) := digit (ls i).toFinset (r i)
  have hl : P X ls := primeList_bits hD hA hs ht
  have hn (i : I) : (ls i).Nodup := primeList_nodup _ _
  have hu : PFOnList X ls u := by
    intro J Y ι s ℓ hmem hℓ
    have hp (j : J) : ℓ j ∈ primes (D (ι j)) (A (ι j)) := List.mem_toFinset.mpr (hmem j)
    letI : ∀ j, NeZero (ℓ j) := fun j => ⟨(primes_spec (hp j)).1.ne_zero⟩
    have hc := cofactor_bits (hl.pull s) (fun _ => hn _) hℓ
    exact (hℓ.zmul (hr s hℓ hp) (hℓ.zinv (hℓ.znatCast hc))).zval
  let f (i : I) (ℓ : ℕ) := (u i ℓ : ℤ) * cofactor (ls i).toFinset ℓ
  have hm : P X (fun i => (ls i).map (f i)) := by
    refine hl.map ?_
    intro J Y ι s ℓ hmem hℓ
    exact (hu s hmem hℓ).intCast.imul (cofactor_bits (hl.pull s) (fun _ => hn _) hℓ).intCast
  have hv : P X (fun i => ∑ ℓ ∈ (ls i).toFinset, f i ℓ) :=
    (list_isum hm).congr fun i => (List.sum_toFinset _ (hn i)).symm
  exact hv.isub ((carry_bits hl hn hu).intCast.imul (modulus_bits hl hn).intCast)

end ECSolve.Scalar
