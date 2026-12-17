import ECSolve.PaperUniformizerCoeffSigned

namespace ECSolve.FineDigits.Newton.Formula
open ECIdentity Joint ExplicitPowers Scales Digits
open PaperRate PaperRate.LiftedSearch Primary TraceCRT.BinaryPT
variable {n m a w h k : ℕ} {ι : Type*} [LinearOrder ι]

theorem all_degree (e : Fin m ≃ ι) (b : Fin k → ℕ) (v : Fin h → ι → Formula n)
    (r : Fin k → ι → Formula n) (Q : Fin a → Formula n) (l : Fin h → Formula n)
    (p : Fin k → Piece n) (x : Fin n → ℤ) :
    eval x (all e b v r Q l p none) =
      (∑ i, chooseTwo (eval x (l i))) +
      ∑ j, if (p j).cone then chooseTwo (eval x (p j).l) +
        Signed.energy (eval x (p j).nu) (eval x (p j).y) else chooseTwo (eval x (p j).l) := by
  simp only [all,eval,sigma_eval]
  congr 1
  exact Finset.sum_congr rfl fun j _ => ((p j).evals (b j) x).2.2

def signedE [Fintype ι] (v : ι → ℤ) (b : ℕ) (s z : ℤ) : Tag ι a → ℤ :=
  Sum.elim (fun i : Fin 3 => if i.val = 0 then s else if i.val = 1 then
    ((b:ℤ)^2-1)*Scales.D v else -1)
  (Sum.elim (fun i => chooseTwo ((b:ℤ)*v i) - chooseTwo (v i) + v i*z)
  (Sum.elim (fun i => (1-(b:ℤ)^2)*Scales.A v i)
  (Sum.elim (fun r => (1-(b:ℤ)^2)*Scales.B v r.1 r.2) (fun _ => 0))))

theorem all_tag [Fintype ι] (e : Fin m ≃ ι) (b : Fin k → ℕ) (v : Fin h → ι → Formula n)
    (r : Fin k → ι → Formula n) (Q : Fin a → Formula n) (l : Fin h → Formula n)
    (p : Fin k → Piece n) (x : Fin n → ℤ) (t : Tag ι a) :
    eval x (all e b v r Q l p (some t)) =
      (∑ i, ordinaryE (fun u => eval x (v i u)) (eval x (l i)) t) +
      (∑ j, signedE (fun u => eval x (r j u)) (b j)
        (eval x (p j).sign) (eval x ((p j).argument (b j))) t) +
      externalE (fun i => eval x (Q i)) t := by
  simp only [all,eval,sigma_eval,ordinary_eval,quotient_eval,signedE]
  rcases t with i|i|i|ij|i <;> rfl

attribute [local instance] Pullback.colOrder

theorem all_batch_budget (c h₀ : ℕ) : ∃ j, ∀ (D : CurveInput) (m h k n w : ℕ),
    let q := bitSpan D.q
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    ∀ {F : Type} [Field F] (unit : List F) (rows : List (List F)) (nodes : List F)
      (e : Fin m ≃ Col (width D)) (b : Fin k → ℕ)
      (v : Fin h → Col (width D) → Formula n) (r : Fin k → Col (width D) → Formula n)
      (Q : Fin (Edge.labelCount (width D)) → Formula n) (l : Fin h → Formula n)
      (p : Fin k → Piece n),
      m ≤ overhead c q → h ≤ overhead c q → k ≤ overhead c q →
      n ≤ overhead c q → w ≤ overhead c q → nodes.length ≤ overhead h₀ q*(input D).B^2 →
      (∀ j, (b j).log2 ≤ w) → (∀ i u, (v i u).weight ≤ w) →
      (∀ j u, (r j u).weight ≤ w) → (∀ i, (Q i).weight ≤ w) →
      (∀ i, (l i).weight ≤ w) → (∀ j, (p j).Small w) →
      (formulaBatch M unit rows (all e b v r Q l p) nodes).cost ≤ overhead j q*(input D).B^6 := by
  obtain ⟨a,ha⟩ := allWeight_budget c
  obtain ⟨j,hj⟩ := formulaBatch_budget a c h₀
  refine ⟨j, fun D m h k n w {F} _ unit rows nodes e b v r Q l p hm hh hk hn hw hz hb hv hr hQ hl hp =>
    hj D n unit rows _ nodes (fun t => (all_weight e b v r Q l p hb hv hr hQ hl hp t).trans
      (ha _ _ _ _ _ (bitSpan_gt_one _) hm hh hk hw)) hn hz⟩

open Finset
variable {R : Type*} [CommRing R] [Fintype ι]

theorem signed_prod (A : Bases R ι a) (v : ι → ℤ) (b : ℕ) (s z : ℤ) :
    ∏ i, bases A i ^ signedE v b s z i =
      quotientScale b v A.g A.U A.x A.y * (A.lam⁻¹ *
        ((-1 : Rˣ)^s * (argument v A.U)^z)) := by
  simp only [bases,signedE,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.prod_prod_type]
  simp [Fin.prod_univ_succ]
  have hx (x : Rˣ) (e : ℤ) :
      x ^ ((1-(b:ℤ)^2) * e) = (x^e)^(1-(b:ℤ)^2) := zpow_mul' _ _ _
  simp only [hx]
  simp only [quotientScale,argument,mixed,zpow_add,zpow_mul,prod_mul_distrib,prod_zpow,mul_zpow]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem all_mon (A : Bases R ι a) (e : Fin m ≃ ι) (b : Fin k → ℕ) (v : Fin h → ι → Formula n)
    (r : Fin k → ι → Formula n) (Q : Fin a → Formula n) (l : Fin h → Formula n)
    (p : Fin k → Piece n) (x : Fin n → ℤ) :
    mon A (fun t => eval x (all e b v r Q l p (some t))) =
      (∏ i, (thetaScale (fun u => eval x (v i u)) A.g A.U A.x A.y *
        ((-1 : Rˣ)^eval x (l i) * (argument (fun u => eval x (v i u)) A.U)^eval x (l i))).val) *
      (∏ j, (quotientScale (b j) (fun u => eval x (r j u)) A.g A.U A.x A.y *
        (A.lam⁻¹ * ((-1 : Rˣ)^eval x (p j).sign *
          (argument (fun u => eval x (r j u)) A.U)^eval x ((p j).argument (b j))))).val) *
      (∏ i, A.c i ^ eval x (Q i)).val := by
  simp only [all_tag,mon_add,mon_sum]
  simp only [mon_prod,ordinary_prod,signed_prod,external_prod]

end ECSolve.FineDigits.Newton.Formula
