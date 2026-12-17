import ECSolve.PaperNewtonPower

noncomputable section
namespace ECSolve.FineDigits.Newton
open ECIdentity Joint Digits ExplicitPowers Finset Polynomial
open Uniqueness (cut)
open scoped PowerSeries
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]
  {d h k a B n : ℕ}

theorem renumber {Y σ : Type*} {L : Y → σ → ℤ} {f : Y → ℤ}
    (e : σ ≃ Fin n) (hf : Poly L 2 f) :
    Poly (fun y => L y ∘ e.symm) 2 f := by
  obtain ⟨P,hd,he,hi⟩ := hf
  refine ⟨MvPolynomial.rename e P,(MvPolynomial.totalDegree_rename_le _ _).trans hd,?_,?_⟩
  · intro y
    simpa [evalInt,MvPolynomial.eval_rename,Function.comp_def] using he y
  · intro x
    simpa [evalInt,MvPolynomial.eval_rename,Function.comp_def] using hi (x ∘ e)

variable (A : Bases (PowerSeries K) ι a) (b : Fin k → ℕ)
  (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
  (Q : Fin a → Word B d → ℤ) (s : Mode k)

def term (V : (PowerSeries K)ˣ) (r M L : ℕ)
    (u : (Fin n → ℤ) → ℤ) (e : Tag ι a → (Fin n → ℤ) → ℤ)
    (x : Fin n → ℤ) : K[X] :=
  X^(r*(u x).toNat) * representative M (L^2+2) V u x *
    ∏ i, representative M (L^2+2) (bases A i) (e i) x

def bound (n N M L D : ℕ) := D + (N+1)*((n+n*n+1)*(3*(L^2+2)*M))

omit [LinearOrder ι] in
theorem degree (V : (PowerSeries K)ˣ) (r M L D : ℕ)
    (u : (Fin n → ℤ) → ℤ) (e : Tag ι a → (Fin n → ℤ) → ℤ)
    (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ L) (hd : r*(u x).toNat ≤ D) :
    (term A V r M L u e x).natDegree ≤ bound n (Fintype.card (Tag ι a)) M L D := by
  unfold term bound
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (by rwa [natDegree_X_pow] : (X^(r*(u x).toNat) : K[X]).natDegree ≤ D)
      (rep_degree M V u hx)))
    ((natDegree_prod_le _ _).trans (sum_le_sum (s := univ) fun i _ =>
      rep_degree M (bases A i) (e i) hx))).trans_eq ?_)
  simp only [sum_const,card_univ,smul_eq_mul]
  ring

theorem joint (V : (PowerSeries K)ˣ) (r M L D : ℕ) (S : Finset (Point B d h k))
    (pack : Point B d h k → Fin n → ℤ)
    (ht : Poly pack 2 (fun p => (T s p : ℤ)))
    (he : ∀ i, Poly pack 2 (E b v w Q s i))
    (hx : ∀ p ∈ S, ∀ i, (pack p i).natAbs ≤ L)
    (hd : ∀ p ∈ S, r*T s p ≤ D) :
    ∃ u e, let P := ∑ p ∈ S, term A V r M L u e (pack p)
           P.natDegree ≤ bound n (Fintype.card (Tag ι a)) M L D ∧
           cut K M (P : PowerSeries K) = cut K M
             (∑ p ∈ S, jointTerm (PowerSeries.X^r * V.val) A b v w Q s p) := by
  obtain ⟨u,hu,eu⟩ := ht.extend
  choose e hp ep using fun i => (he i).extend
  refine ⟨u,e, natDegree_sum_le_of_forall_le _ _ (fun p h => degree _ _ _ _ _ _ _ _ _
    (hx p h) (by simpa [eu] using hd p h)),?_⟩
  rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun p h => ?_
  rw [term,map_mul,map_mul,map_prod,map_mul,map_mul,map_prod]
  simp_rw [Polynomial.coeToPowerSeries.ringHom_apply,rep_cut M V hu (hx p h)]
  have hrep (i : Tag ι a) := rep_cut M (bases A i) (hp i) (hx p h)
  simp_rw [hrep,ep,eu,Int.toNat_natCast]
  rw [joint_eq,mul_pow,← pow_mul]
  simp [Boxes.zp,map_prod]
end ECSolve.FineDigits.Newton
