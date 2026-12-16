import ECSolve.PaperQuotientSplitDestination
import ECSolve.PaperTeichCRT

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Reassembly Primary ShortBox Teich Lifted Grid Finset Polynomial Uniqueness
variable (B : Presentation) {N M : ℕ}

def jetCoeff (i : Fin (M+1)) : Jet (RingAt B N) M →+ RingAt B N where
  toFun x := PowerSeries.coeff i.val (reprSeries M x)
  map_zero' := by
    have h := (cut_eq M (reprSeries M (0 : Jet (RingAt B N) M)) 0).mp
      (by rw [cut_repr,map_zero]) i.val i.isLt
    simpa using h
  map_add' x y := by
    have h := (cut_eq M (reprSeries M (x+y)) (reprSeries M x + reprSeries M y)).mp
      (by rw [cut_repr,map_add,cut_repr,cut_repr]) i.val i.isLt
    simpa using h

theorem interpolate_poly {r H : ℕ} (P : ℤ[X]) (S : Finset ℕ)
    (v : ∀ ℓ, ZMod ℓ → ZMod ℓ) (hs : ∀ ℓ ∈ S, ℓ.Prime)
    (hc : H+4 ≤ S.card) (hd : ∀ ℓ ∈ S, r < ℓ)
    (hp : P.natDegree ≤ r) (hw : size P ≤ 2^H)
    (hv : ∀ ℓ ∈ S, ∀ z, v ℓ z = (P.map (Int.castRingHom (ZMod ℓ))).eval z) :
    Teich.interpolate r S v = P := by
  have hr (ℓ) (hℓ : ℓ ∈ S) :
      Lifted.Signed.residues ℓ (v ℓ) = P.map (Int.castRingHom (ZMod ℓ)) := by
    let _ : Fact ℓ.Prime := ⟨hs ℓ hℓ⟩
    rw [Lifted.Signed.residues,dite_eq_left (hs ℓ hℓ)]
    symm
    apply Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _)
    · refine degree_le_natDegree.trans_lt ?_
      rw [card_univ,ZMod.card]
      exact_mod_cast natDegree_map_le.trans_lt (hp.trans_lt (hd ℓ hℓ))
    · exact fun z _ => (hv ℓ hℓ z).symm
  refine Eq.trans ?_ (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm
  refine sum_congr rfl fun j _ => ?_
  have h := ShortCRT.recover_in_ring ℤ hs (fun ℓ => (Lifted.Signed.residues ℓ (v ℓ)).coeff j)
    (P.coeff j) (by intro ℓ hℓ; rw [hr ℓ hℓ,coeff_map]; rfl)
    (prime_budget hs hc hw j)
  simp only [Int.cast_id] at h
  unfold readCoeff
  rw [h]

theorem recover_jet {N : ℕ} (hN : 0 < N) (x : Jet (RingAt B N) M)
    (P : Fin (M+1) → ℤ[X])
    (hp : ∀ i, proj B N (P i) = jetCoeff B i ((N:Jet (RingAt B N) M)*x)) :
    cut B.K M (PowerSeries.mk fun i =>
      if hi : i < M+1 then recover B N (P ⟨i,hi⟩) else 0) = jetDown B N M x := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  change _ = cut B.K M (PowerSeries.map (down B N) y)
  rw [cut_eq]
  intro i hi
  rw [PowerSeries.coeff_mk,dite_eq_left hi,PowerSeries.coeff_map]
  have he := hp ⟨i,hi⟩
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul] at he
  have he' : jetCoeff B (N := N) ⟨i,hi⟩ (cut _ M y) = PowerSeries.coeff i y :=
    (cut_eq M _ _).mp (cut_repr M _) i hi
  rw [he'] at he
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (PowerSeries.coeff i y)
  rw [← hz] at he ⊢
  exact recover_ok B hN (n := height B N) (Nat.le_mul_of_pos_left _ B.degree_pos) _ z he


variable {U : Type} (s : Finset U) (c : U → ℤ) (P : Fin (M+1) → U → ℤ[X])

def sampled (i : Fin (M+1)) {ℓ : ℕ} (z : ZMod ℓ) :=
  ∑ u ∈ s, (c u:ZMod ℓ) * eval₂ (Int.castRingHom (ZMod ℓ)) z (P i u)

def budget (m W R : ℕ) := Nat.clog 2 m + Nat.clog 2 W + Nat.clog 2 R

def sampledJet (N M r : ℕ) (S : Finset ℕ)
    (v : Fin (M+1) → ∀ ℓ, ZMod ℓ → ZMod ℓ) :=
  cut B.K M (PowerSeries.mk fun i =>
    if hi : i < M+1 then recover B N (Teich.interpolate r S (v ⟨i,hi⟩)) else 0)

theorem samples_exact {r W R : ℕ} (S : Finset ℕ)
    (v : Fin (M+1) → ∀ ℓ, ZMod ℓ → ZMod ℓ)
    (hs : ∀ ℓ ∈ S, ℓ.Prime) (hc : budget s.card W R + 4 ≤ S.card)
    (hd : ∀ ℓ ∈ S, r < ℓ)
    (hp : ∀ i, ∀ u ∈ s, (P i u).natDegree ≤ r)
    (hw : ∀ u ∈ s, (c u).natAbs ≤ W) (hr : ∀ i, ∀ u ∈ s, size (P i u) ≤ R)
    (hv : ∀ i, ∀ ℓ ∈ S, ∀ z, v i ℓ z = sampled s c P i z)
    (hN : 0 < N) (x : Jet (RingAt B N) M)
    (hx : ∀ i, ∑ u ∈ s, (c u:RingAt B N) * proj B N (P i u) =
      jetCoeff B i ((N:Jet (RingAt B N) M)*x)) :
    sampledJet B N M r S v = jetDown B N M x := by
  refine recover_jet B hN x (fun i => Teich.interpolate r S (v i)) ?_
  intro i
  let Q := ∑ u ∈ s, C (c u) * P i u
  have hd' : Q.natDegree ≤ r :=
    natDegree_sum_le_of_forall_le _ _ fun u hu => (natDegree_C_mul_le _ _).trans (hp i u hu)
  have hw' : size Q ≤ 2^budget s.card W R := by
    apply (size_sum _ _).trans
    trans s.card * (W * R)
    · rw [← smul_eq_mul,← sum_const]
      refine sum_le_sum fun u hu => (size_mul _ _).trans (Nat.mul_le_mul ?_ (hr i u hu))
      rw [← monomial_zero_left,size_monomial]
      exact hw u hu
    rw [budget,pow_add,pow_add,← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
      (Nat.le_pow_clog (by decide) _)) (Nat.le_pow_clog (by decide) _)
  have hv' (ℓ) (hl : ℓ ∈ S) (z : ZMod ℓ) :
      v i ℓ z = (Q.map (Int.castRingHom (ZMod ℓ))).eval z := by
    rw [hv i ℓ hl z,Polynomial.eval_map,← coe_eval₂RingHom]
    simp only [Q,sampled,map_sum,map_mul,coe_eval₂RingHom,eval₂_C,Int.coe_castRingHom]
  rw [interpolate_poly Q S (v i) hs hc hd hd' hw' hv',← hx]
  have he (w : ℤ) : proj B N (C w) = (w:RingAt B N) :=
    DFunLike.congr_fun (RingHom.ext_int ((proj B N).comp C) (Int.castRingHom _)) w
  simp only [Q,map_sum,map_mul,he]

end ECSolve.FineDigits.Signed
