import ECSolve.PaperQuotientSplitNewtonGrid

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Finset Polynomial Reassembly Newton
variable {M d w e u R : ℕ} {P Q : Bi}

def Small (M R : ℕ) (P : Bi) (d w : ℕ) :=
  ∀ i ≤ M, (P.coeff i).natDegree ≤ d ∧ size (P.coeff i) ≤ R^w

theorem Small.mul (hp : Small M R P d w) (hq : Small M R Q e u) (hR : M+1 ≤ R) :
    Small M R (P*Q) (d+e) (w+u+1) := by
  intro i hi
  rw [coeff_mul]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_mul_le.trans ?_
    rw [Finset.mem_antidiagonal] at hj
    exact Nat.add_le_add (hp j.1 (by omega)).1 (hq j.2 (by omega)).1
  · refine (size_sum _ _).trans ?_
    rw [pow_succ,pow_add,mul_comm _ R]
    apply le_trans _ (Nat.mul_le_mul_right _ ((Nat.succ_le_succ hi).trans hR))
    rw [Nat.succ_eq_add_one,← Finset.Nat.card_antidiagonal i,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun j hj => (size_mul _ _).trans ?_
    rw [Finset.mem_antidiagonal] at hj
    exact Nat.mul_le_mul (hp j.1 (by omega)).2 (hq j.2 (by omega)).2

theorem small_X (k : ℕ) : Small M R (X^k) 0 0 := by
  intro i _
  rw [coeff_X_pow]
  split
  · simp [size_one]
  · simp [size]

theorem small_one : Small M R 1 0 0 := by simpa using small_X (M:=M) (R:=R) 0

theorem Small.pow (hp : Small M R P d w) (hR : M+1 ≤ R) (k : ℕ) :
    Small M R (P^k) (d*k) ((w+1)*k) := by
  induction k with
  | zero => simpa using (small_one (M:=M) (R:=R))
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc]
    exact ih.mul hp hR

theorem small_prod {ι : Type*} (S : Finset ι) (f : ι → Bi)
    (hp : ∀ i, Small M R (f i) d w) (hR : M+1 ≤ R) :
    Small M R (∏ i ∈ S, f i) (d*S.card) ((w+1)*S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (small_one (M:=M) (R:=R))
  | @insert i s hi ih =>
    rw [prod_insert hi,mul_comm,card_insert_of_notMem hi,Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc]
    exact ih.mul (hp i) hR

theorem Small.mono (hp : Small M R P d w) (hR : 0 < R) (hd : d ≤ e) (hw : w ≤ u) :
    Small M R P e u := fun i hi =>
  ⟨(hp i hi).1.trans hd,(hp i hi).2.trans (Nat.pow_le_pow_right hR hw)⟩


variable (B : Presentation) (N M : ℕ) {n a L : ℕ}

def baseSize := M+1 + B.degree * precision B N

theorem base_le : M+1 ≤ baseSize B N M := Nat.le_add_right _ _

theorem encode_small (x : J B N M) :
    Small M (baseSize B N M) (encode B N M x) B.degree 1 := by
  intro i hi
  rw [encode,PowerSeries.coeff_trunc,ite_eq_left (Nat.lt_succ_of_le hi),
    PowerSeries.coeff_mk,pow_one]
  exact ⟨(compact_degree _ _ _).le,(compact_size _ _ _).trans (Nat.le_add_left _ _)⟩

theorem pack_small (U : (J B N M)ˣ) (v : (Fin n → ℤ) → ℤ)
    (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ L) :
    Small M (baseSize B N M) (packPower B N M L U v x)
      (B.degree*(3*(L^2+2))*Fintype.card (Index n))
      ((6*(L^2+2)+1+1)*Fintype.card (Index n)) := by
  have hr := base_le B N M
  unfold packPower
  apply small_prod _ _ _ hr
  intro i
  have hh : (basis x i + (L^2+2:ℕ)).toNat ≤ 2*(L^2+2) := by
    have hi := basis_bound hx i
    omega
  refine ((((encode_small B N M _).pow hr _).mul
    ((encode_small B N M _).pow hr _) hr).mono (by omega) ?_ ?_)
  · rw [← Nat.left_distrib]
    exact Nat.mul_le_mul_left _ (by omega)
  · omega

def degreeBound (L n a : ℕ) :=
  B.degree * (3*(L^2+2)) * Fintype.card (Index n) * (Fintype.card (Edge.Tag a)+1)

def costBound (L n a : ℕ) :=
  ((6*(L^2+2)+1+1)*Fintype.card (Index n)+1) * (Fintype.card (Edge.Tag a)+1)+1

attribute [local instance] Pullback.colOrder
theorem vector_small (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (J B N M) a) (F : Option (Edge.Tag a) → Formula n)
    (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ L) :
    Small M (baseSize B N M) (vector B N M L s V C F x)
      (degreeBound B L n a) (costBound L n a) := by
  have hr := base_le B N M
  have hp := (small_X (M := M) (R := baseSize B N M)
    (s*((F none).value x).toNat)).mul (pack_small B N M (unitJet B N M V) (F none).value x hx) hr
  unfold vector
  have hq := small_prod univ
    (fun i => packPower B N M L (Joint.bases C i) (F (some i)).value x)
    (fun i => pack_small B N M _ _ x hx) hr
  refine (hp.mul hq hr).mono (by omega) ?_ ?_
  · rw [card_univ,degreeBound,Nat.mul_add _ (Fintype.card (Edge.Tag a)) 1,mul_one]
    exact le_of_eq (by rw [zero_add,add_comm])
  · rw [card_univ,costBound,Nat.mul_add _ (Fintype.card (Edge.Tag a)) 1,mul_one]
    exact le_of_eq (by rw [zero_add,add_comm _ (_ * _)])

end ECSolve.FineDigits.Signed.Compress
