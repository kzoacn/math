import ECSolve.PaperTeichCompact
import ECSolve.PaperSignedSamples

noncomputable section
namespace ECSolve.ShortBox.Teich
open Primary Polynomial Finset ECIdentity Reassembly Lifted
variable (B : Presentation) (D : ℕ) {I U : Type} [Fintype I]
    (s : Finset U) (c : U → ℤ) (b : I → B.K) (e : U → I → ℕ)

def weighted := ∑ u ∈ s, C (c u) * product B D b (e u)

def sample {ℓ : ℕ} (z : ZMod ℓ) :=
  ∑ u ∈ s, (c u : ZMod ℓ) *
    ∏ i, eval₂ (Int.castRingHom (ZMod ℓ)) z (digit B D (b i)) ^ e u i

theorem sample_eq {ℓ : ℕ} (z : ZMod ℓ) :
    ((weighted B D s c b e).map (Int.castRingHom (ZMod ℓ))).eval z =
      sample B D s c b e z := by
  rw [eval_map,← coe_eval₂RingHom]
  unfold weighted sample product
  simp only [map_sum,map_mul,map_prod,map_pow,coe_eval₂RingHom,eval₂_C,Int.coe_castRingHom]

variable {J W : ℕ}

theorem degree (he : ∀ u ∈ s, ∑ i, e u i ≤ J) :
    (weighted B D s c b e).natDegree ≤ J*(B.degree-1) := by
  exact natDegree_sum_le_of_forall_le _ _ fun u hu =>
    (natDegree_C_mul_le _ _).trans ((product_degree _ _ _ _).trans
      (Nat.mul_le_mul_right _ (he u hu)))

def bits (m W J : ℕ) := Nat.clog 2 m + Nat.clog 2 W + Nat.clog 2 (B.degree*precision B D)*J

theorem growth (he : ∀ u ∈ s, ∑ i, e u i ≤ J) (hw : ∀ u ∈ s, (c u).natAbs ≤ W) :
    size (weighted B D s c b e) ≤ 2^bits B D s.card W J := by
  have hp := Nat.mul_pos B.degree_pos (prec_pos B D)
  apply (size_sum _ _).trans
  trans s.card * (W * (B.degree*precision B D)^J)
  · rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun u hu => (size_mul _ _).trans (Nat.mul_le_mul ?_
      ((product_size _ _ _ _).trans (Nat.pow_le_pow_right hp (he u hu))))
    rw [← monomial_zero_left,size_monomial]
    exact hw u hu
  rw [bits,pow_add,pow_add,pow_mul,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.le_pow_clog (by decide) _)) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

def interpolate (N : ℕ) (S : Finset ℕ) (v : ∀ ℓ, ZMod ℓ → ZMod ℓ) :=
  ∑ j ∈ range (N+1), C (readCoeff ℤ S (fun ℓ => Signed.residues ℓ (v ℓ)) j) * X^j

theorem reconstruct (he : ∀ u ∈ s, ∑ i, e u i ≤ J) (hw : ∀ u ∈ s, (c u).natAbs ≤ W)
    (S : Finset ℕ) (v : ∀ ℓ, ZMod ℓ → ZMod ℓ)
    (hs : ∀ ℓ ∈ S, ℓ.Prime) (hc : bits B D s.card W J + 4 ≤ S.card)
    (hd : ∀ ℓ ∈ S, J*(B.degree-1) < ℓ)
    (hv : ∀ ℓ ∈ S, ∀ z, v ℓ z = sample B D s c b e z) :
    interpolate (J*(B.degree-1)) S v = weighted B D s c b e := by
  let P := weighted B D s c b e
  have hp : P.natDegree ≤ J*(B.degree-1) := degree B D s c b e he
  have hr (ℓ) (hℓ : ℓ ∈ S) : Signed.residues ℓ (v ℓ) = P.map (Int.castRingHom (ZMod ℓ)) := by
    let _ : Fact ℓ.Prime := ⟨hs ℓ hℓ⟩
    rw [Signed.residues,dite_eq_left (hs ℓ hℓ)]
    symm
    apply Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _)
    · refine degree_le_natDegree.trans_lt ?_
      rw [card_univ,ZMod.card]
      exact_mod_cast natDegree_map_le.trans_lt (hp.trans_lt (hd ℓ hℓ))
    · exact fun z _ => (sample_eq B D s c b e z).trans (hv ℓ hℓ z).symm
  refine Eq.trans ?_ (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm
  refine sum_congr rfl fun j _ => ?_
  have h := ShortCRT.recover_in_ring ℤ hs (fun ℓ => (Signed.residues ℓ (v ℓ)).coeff j)
    (P.coeff j) (by intro ℓ hℓ; rw [hr ℓ hℓ,coeff_map]; rfl)
    (prime_budget hs hc (growth B D s c b e he hw) j)
  simp only [Int.cast_id] at h
  unfold readCoeff
  rw [h]

open Grid

theorem from_samples {A V m g : ℕ} (l : Level A m) (d : Fin m → ℕ)
    (hd : ∀ i, d i ≤ g) (S : Finset (Vec m)) (sign : Vec m → ℤ) (f : Vec m → B.K)
    (hs : ∀ x, sign x ≠ 0 → f x ≠ 0 → x ∈ S)
    (hc : ∀ x, sign x ≠ 0 → f x ≠ 0 → Covers A V d x)
    (expo : Point m g → I → ℕ)
    (hf : ∀ u ∈ Free.space A V g d, sign (output A d u) ≠ 0 →
      (∏ i, b i ^ expo u i) = f (output A d u))
    (he : ∀ u ∈ Free.space A V g d, ∑ i, expo u i ≤ J)
    (hw : ∀ u ∈ Free.space A V g d, (Grid.coeff l u * sign (output A d u)).natAbs ≤ W)
    (T : Finset ℕ) (v : ∀ ℓ, ZMod ℓ → ZMod ℓ)
    (ht : ∀ ℓ ∈ T, ℓ.Prime)
    (hb : bits B (Free.mass l g d) (Free.space A V g d).card W J + 4 ≤ T.card)
    (hp : ∀ ℓ ∈ T, J*(B.degree-1) < ℓ)
    (hv : ∀ ℓ ∈ T, ∀ z, v ℓ z = sample B (Free.mass l g d) (Free.space A V g d)
      (fun u => Grid.coeff l u * sign (output A d u)) b expo z) :
    recover B (Free.mass l g d) (interpolate (J*(B.degree-1)) T v) =
      ∑ x ∈ S, (sign x:B.K)*f x := by
  rw [reconstruct B _ _ _ _ _ he hw T v ht hb hp hv]
  exact grid B l d hd S sign f hs hc (fun u => product B (Free.mass l g d) b (expo u))
    (fun u hu hn => by rw [product_proj,hf u hu hn])

end ECSolve.ShortBox.Teich
