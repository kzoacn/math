import ECSolve.ScalarRound

/-!
# Deterministic tables in an auxiliary prime field

The primitive root and individual exponents are obtained by bounded
search. The decoder handles the zero of a lifted base by a separate
branch. Every exponent supplied to this branch is strictly positive.
-/

namespace ECSolve.Scalar

open Finset ECIdentity

variable {ℓ d L : ℕ}

def firstHit (n : ℕ) (test : ℕ → Bool) : ℕ :=
  ((List.range n).find? test).getD 0

theorem firstHit_spec {n : ℕ} {test : ℕ → Bool} (h : ∃ j < n, test j = true) :
    firstHit n test < n ∧ test (firstHit n test) = true := by
  unfold firstHit
  cases he : (List.range n).find? test with
  | none =>
    obtain ⟨j,hj,ht⟩ := h
    exact (List.find?_eq_none.mp he j (List.mem_range.mpr hj) ht).elim
  | some j => exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some he), List.find?_some he⟩

def rootTest (ℓ a : ℕ) : Bool :=
  decide ((a : ZMod ℓ) ^ (ℓ-1) = 1) &&
    (List.range (ℓ-1)).all fun i => decide (i = 0) || !decide ((a : ZMod ℓ)^i = 1)

def generator (ℓ : ℕ) : ZMod ℓ := firstHit ℓ (rootTest ℓ)

def shortLog (g b : ZMod ℓ) : ℕ := firstHit (ℓ-1) (fun i => decide (b = g^i))

theorem rootTest_iff (hℓ : 1 < ℓ) (a : ℕ) :
    rootTest ℓ a = true ↔ IsPrimitiveRoot (a : ZMod ℓ) (ℓ - 1) := by
  simp only [rootTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    IsPrimitiveRoot.iff (Nat.sub_pos_of_lt hℓ)]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi hlt
    exact (h i hlt).resolve_left hi.ne'
  · intro h i hi
    exact or_iff_not_imp_left.mpr fun hne => h i (Nat.pos_of_ne_zero hne) hi

theorem generator_spec [Fact ℓ.Prime] : IsPrimitiveRoot (generator ℓ) (ℓ-1) := by
  have hℓ := (Fact.out : ℓ.Prime).one_lt
  obtain ⟨g,hg⟩ := ExactNode.generator_exists ℓ
  have hex : ∃ j < ℓ, rootTest ℓ j = true := by
    refine ⟨g.val,g.val_lt,(rootTest_iff hℓ _).mpr ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact hg
  exact (rootTest_iff hℓ _).mp (firstHit_spec hex).2

theorem shortLog_spec [Fact ℓ.Prime] {b : ZMod ℓ} (hb : b ≠ 0) :
    shortLog (generator ℓ) b < ℓ-1 ∧ b = generator ℓ ^ shortLog (generator ℓ) b := by
  obtain ⟨j,hj,he⟩ := (ExactNode.short_exponent generator_spec hb).exists
  have h := firstHit_spec (test := fun i => decide (b = generator ℓ ^ i))
    ⟨j,hj,decide_eq_true he⟩
  exact ⟨h.1,of_decide_eq_true h.2⟩

namespace Domain

variable {σ β : Type*} (B : Domain σ d) [Fintype β]

def logs (b : β → ZMod ℓ) (i : β) := shortLog (generator ℓ) (b i)

def primeNode (run : Solver) (L : ℕ) (b : β → ZMod ℓ) (p : β → (σ → ℤ) → ℤ) : ZMod ℓ :=
  if ∀ i, b i ≠ 0 then
    let t := B.query (ExactNode.combined (logs b) p) ℓ L run
    t.decode (generator ℓ) (rootBits ℓ L d + 2) (phaseBits ℓ L d + 2)
  else 0

variable [Fintype σ] [DecidableEq σ]

theorem combine {p : β → (σ → ℤ) → ℤ} (hp : ∀ i, B.Quadratic (p i)) (a : β → ℕ) :
    B.Quadratic (ExactNode.combined a p) := by
  unfold Quadratic at hp
  choose P hd he using hp
  refine ⟨∑ i, MvPolynomial.C (a i : ℚ) * P i, ?_, ?_⟩
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C,zero_add]; exact hd i)
  · intro z hz
    simp only [Joint.evalInt, map_sum, map_mul, MvPolynomial.eval_C,
      ExactNode.combined, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    exact sum_congr rfl fun i _ => congrArg (_ * ·) (he i z hz)

theorem primeNode_correct [Fact ℓ.Prime] {run : Solver} (hv : Valid run)
    (b : β → ZMod ℓ) {p : β → (σ → ℤ) → ℤ}
    (hp : ∀ i, B.Quadratic (p i)) (hn : ∀ z ∈ B.box, ∀ i, 0 < p i z)
    (hw : ∀ i, B.len i ≤ L) :
    B.primeNode run L b p = Flatten.Node B.box b p := by
  by_cases hb : ∀ i, b i ≠ 0
  · rw [primeNode, if_pos hb]
    have he (i : β) : b i = generator ℓ ^ logs b i := (shortLog_spec (hb i)).2
    refine (B.decode_product generator_spec (B.combine hp (logs b)) he hw
      (B.query_accurate _ (Fact.out : ℓ.Prime).one_lt L hv)).trans ?_
    refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hn z hz i).le]
  · rw [primeNode, if_neg hb, Flatten.Node]
    obtain ⟨i,hi⟩ := not_forall.mp hb
    have hzero : b i = 0 := not_not.mp hi
    symm
    exact sum_eq_zero fun z hz => prod_eq_zero (mem_univ i)
      (by rw [hzero, zero_pow (show (p i z).toNat ≠ 0 by have := hn z hz i; omega)])

end Domain
end ECSolve.Scalar
