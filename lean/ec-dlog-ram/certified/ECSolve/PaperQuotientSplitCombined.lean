import ECSolve.PaperQuotientSplitGuard

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Reassembly Primary ShortBox Teich Lifted Grid Finset Polynomial Uniqueness
variable {A M g m h k D : ℕ}

def nonzero (ℓ : ℕ) (v : ZMod ℓ → ZMod ℓ) : ZMod ℓ → ZMod ℓ :=
  if h : ℓ.Prime then
    letI : Fact ℓ.Prime := ⟨h⟩
    fun z => (Lagrange.interpolate (univ.erase 0) id v).eval z
  else v

theorem fill {ℓ r : ℕ} (hℓ : ℓ.Prime) (hd : r+1 < ℓ) (P : ℤ[X]) (hp : P.natDegree ≤ r)
    (v : ZMod ℓ → ZMod ℓ) (hv : ∀ z, z ≠ 0 → v z = (P.map (Int.castRingHom (ZMod ℓ))).eval z)
    (z : ZMod ℓ) :
    nonzero ℓ v z = (P.map (Int.castRingHom (ZMod ℓ))).eval z := by
  let  : Fact ℓ.Prime := ⟨hℓ⟩
  rw [nonzero,dite_eq_left hℓ]
  apply congrArg (Polynomial.eval z)
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _)
  · refine degree_le_natDegree.trans_lt ?_
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    exact_mod_cast natDegree_map_le.trans_lt (hp.trans_lt (by omega : r < ℓ-1))
  exact fun x hx => (hv x (mem_erase.mp hx).1).symm

theorem fill_sample {U : Type} {ℓ r : ℕ} (hℓ : ℓ.Prime) (hd : r+1 < ℓ)
    (s : Finset U) (c : U → ℤ) (P : Fin (M+1) → U → ℤ[X])
    (i : Fin (M+1)) (hp : ∀ u ∈ s, (P i u).natDegree ≤ r)
    (v : ZMod ℓ → ZMod ℓ) (hv : ∀ z, z ≠ 0 → v z = sampled s c P i z)
    (z : ZMod ℓ) : nonzero ℓ v z = sampled s c P i z := by
  let Q := ∑ u ∈ s, C (c u) * P i u
  have hd' : Q.natDegree ≤ r :=
    natDegree_sum_le_of_forall_le _ _ fun u hu => (natDegree_C_mul_le _ _).trans (hp u hu)
  have he (x : ZMod ℓ) : sampled s c P i x = (Q.map (Int.castRingHom (ZMod ℓ))).eval x := by
    rw [Polynomial.eval_map,← coe_eval₂RingHom]
    simp only [Q,sampled,map_sum,map_mul,coe_eval₂RingHom,eval₂_C,Int.coe_castRingHom]
  exact (fill hℓ hd Q hd' v (fun x hx => (hv x hx).trans (he x)) z).trans (he z).symm


variable (q : Fin k → Choice g) (b : Fin k → ℕ) (e : Layout (Slots h q) (Fin k) m)
    (B : Presentation) (u : Fin h → (PowerSeries B.K)ˣ)
    (z : Fin k → (PowerSeries B.K)ˣ) (l : Level A m) (t : PowerSeries B.K)

def combined (M : ℕ) (p : Grid.Point m (2*g)) :=
  let N := Free.mass l (2*g) (levels e q)
  let U := unitJet B N M ∘ u
  let Z := unitJet B N M ∘ z
  lattice e q (join q U Z) (join q (fun _ : Fin h => 1) b) Z b M (A^2+1)
    (cut _ M (series B N t)) univ (output A (levels e q) p)

def points (A D : ℕ) := Free.space A (radius A m D) (2*g) (levels e q)

theorem samples_combined (ht : t.constantCoeff = 0)
    (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2)
    (c : Grid.Point m (2*g) → ℤ)
    (P : Fin (M+1) → Grid.Point m (2*g) → ℤ[X]) {r W R : ℕ} (S : Finset ℕ)
    (v : Fin (M+1) → ∀ ℓ, ZMod ℓ → ZMod ℓ)
    (hs : ∀ ℓ ∈ S, ℓ.Prime) (hcard : budget (points q e A D).card W R + 4 ≤ S.card)
    (hd : ∀ ℓ ∈ S, r+1 < ℓ)
    (hp : ∀ i, ∀ y ∈ points q e A D, (P i y).natDegree ≤ r)
    (hw : ∀ y ∈ points q e A D, (Grid.coeff l y * c y).natAbs ≤ W)
    (hr : ∀ i, ∀ y ∈ points q e A D, size (P i y) ≤ R)
    (hv : ∀ i, ∀ ℓ ∈ S, ∀ x, x ≠ 0 → v i ℓ x =
      sampled (points q e A D) (fun y => Grid.coeff l y * c y) P i x)
    (hP : ∀ i, ∀ y ∈ points q e A D,
      (c y:RingAt B (Free.mass l (2*g) (levels e q))) *
      proj B (Free.mass l (2*g) (levels e q)) (P i y) =
        jetCoeff B i (combined q b e B u z l t M y)) :
    sampledJet B (Free.mass l (2*g) (levels e q)) M r S (fun i ℓ => nonzero ℓ (v i ℓ)) =
      readJet B q u z b e l t M D := by
  let N := Free.mass l (2*g) (levels e q)
  have ht' : (series B N t).constantCoeff = 0 := by
    rw [series,PowerSeries.constantCoeff_mk,PowerSeries.coeff_zero_eq_constantCoeff,ht,map_zero]
  let a := amplitude q (unitJet B N M ∘ u) (unitJet B N M ∘ z) b (A^2+1) M
    (cut _ M (series B N t))
  trans jetDown B N M a
  · refine samples_exact B (points q e A D) (fun y => Grid.coeff l y * c y) P S _
      hs hcard (fun ℓ h => Nat.lt_of_succ_lt (hd ℓ h)) hp hw hr ?_ (Free.mass_pos l _) a ?_
    · intro i ℓ h x
      exact fill_sample (hs ℓ h) (hd ℓ h) _ _ _ _ (hp i) _ (hv i ℓ h) x
    intro i
    unfold a
    rw [← amplitude_sum q _ _ b e l (cut_nilpotent _ ht' M) ha hb hy hc,Free.flatten,map_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [Int.cast_mul,mul_assoc,hP i y hy,← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul]
    rfl
  · rw [readJet_eq _ _ _ _ _ _ _ ht ha hb hy hc]
    have he : jetDown B N M (cut _ M (series B N t)) = cut B.K M t :=
      congrArg (cut B.K M) (down_series B N t)
    unfold a
    rw [map_amplitude,he]
    congr 1 <;> funext j <;> exact down_unit B N M _

end ECSolve.FineDigits.Signed
