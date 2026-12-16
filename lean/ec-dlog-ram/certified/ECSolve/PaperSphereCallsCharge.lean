import ECSolve.PaperSphereCallsLimit
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset Damping FineDigits PaperRate TraceCRT.BinaryPT
open Windows ECIdentity.ShortWindow BinaryEC.Duplication
open ECIdentity.HalfGrid (Choice Choices)
variable {l d N H M t : ℕ} {S : Squares l N} {Q : Quad l} {F : Row l d} {w : Fin d → Interval}

def directCharge (S : Squares l N) (Q : Quad l) (F : Row l d) (w : Fin d → Interval)
    (M t : ℕ) (C : Choices (scales w M t)) (j i : ℕ) (b : Fin d → Bool) :=
  let e := exponent w M t
  let R := Damping.radius w M t
  let A := first w M t
  let B := outer w M t
  foldBranches (m:=d+d) e fun I T =>
    sampleCharge S Q (2+(j:ℚ)/(64*B)) (8*R) (A+i) b (e+1) e
      (Endpoint.lower d (8*R*R)) (Endpoint.upper d (8*R*R) (A+i)) T I
      (budget (d:=d) e B (inner w M t) A) t C F w

def executeCharge (S : Squares l N) (Q : Quad l) (F : Row l d) (w : Fin d → Interval) (M t : ℕ) :=
  ∑ C : Choices (scales w M t), ∑ j ∈ range (outer w M t+1),
    ∑ i ∈ range (inner w M t+1), ∑ b : Fin d → Bool, directCharge S Q F w M t C j i b

theorem RawLimit.mono {K : ℕ} (h : RawLimit S Q F w M t H) (hk : H ≤ K) :
    RawLimit S Q F w M t K :=
  ⟨h.large.trans hk,h.dim.trans hk,h.size.trans hk,h.mass.trans hk,h.exponent.trans hk,
    ⟨fun i => (h.input.weight i).mono hk,fun i => (h.input.form i).mono hk⟩,
    h.phase.mono hk,fun i => (h.forms i).mono hk,
    fun i => (h.left i).trans (Nat.pow_le_pow_right (by decide) hk),
    fun i => (h.length i).trans (Nat.pow_le_pow_right (by decide) hk),
    fun i => (h.levels i).trans hk⟩

theorem fold_charge {m e v : ℕ} (f : Expansion.Mask m → Tree m (treeDepth e) → ℕ)
    (hh : 32 ≤ H) (hm : m ≤ H) (he : e+1 ≤ H)
    (hf : ∀ I T, LeafSmall H T →
      f I T ≤ Fintype.card (Frequency (axes T (e+1) e)) * v) :
    foldBranches e f ≤ callsAt m e * v := by
  unfold callsAt
  rw [foldBranches_eq _ _ 0 0,foldBranches_eq _ _ 0 0,sum_mul]
  apply sum_le_sum
  intro y hy
  have hmem : y.2 ∈ (Expansion.expand (build ℂ m (treeDepth e) (e+1))).indices :=
    (mem_product.mp hy).2
  exact hf _ _ (compiled_small hh hm (e+1) he y.2 hmem)

theorem charge_uniform (u k : ℕ) :
    ∃ v, ∀ {q l d N M t : ℕ} (S : Squares l N) (Q : Quad l) (F : Row l d)
      (w : Fin d → Interval), 1 < q → d ≤ dimension q + 1 →
      exponent w M t+1 ≤ k*ceilSqrt q →
      span (d+d) (treeDepth (exponent w M t))+l ≤ k*ceilSqrt q →
      RawLimit S Q F w M t (overhead u q) →
      (∀ j, 0 ≤ S.weight j) →
      ∀ {Z : Type} (E : Lattice l ≃ Z) (f : Z → ℂ) (x : Z → Fin d → ℤ),
      (Summable fun j => ‖f j‖) → (∑' j, ‖f j‖ ≤ 2^t) →
      (∀ y, f (E y) = factor (S.energy (embed y)) (Q.eval (embed y))) →
      (∀ y j, (F j).eval (embed y) = x (E y) j) →
      executeCharge S Q F w M t ≤ gaussianCalls w M t * overhead v q := by
  obtain ⟨a,ha⟩ := coeffBits_uniform k
  let b := 500*k+150
  let U := u+a+b
  have ho : Low (fun _ q => overhead U q) := ⟨U,fun _ _ _ => le_rfl⟩
  have hlow : Low (fun _ q => room (overhead U q)) := (Low.const 1024).mul ((ho.add (Low.const 1)).pow 2)
  obtain ⟨v,hv⟩ := tree_charge (f:=fun q => room (overhead U q)) hlow k
  refine ⟨v,?_⟩
  intro q l d N M t S Q F w hq hd he hr h hw Z E f x hs ht hu hx
  let e := exponent w M t
  have hdim : d+d ≤ k*ceilSqrt q := (Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ l).trans hr)
  have hg : RawLimit S Q F w M t (overhead U q) :=
    h.mono (Nat.pow_le_pow_right (by positivity) (by unfold U; omega))
  simp only [executeCharge,gaussianCalls,sum_mul]
  refine sum_le_sum fun C _ => sum_le_sum fun j hj => sum_le_sum fun i hi =>
    sum_le_sum fun B _ => ?_
  unfold directCharge
  dsimp only
  refine fold_charge _ (hg.large.trans in_room) (hg.dim.trans in_room)
    ((stage_data hg).1.trans in_room) ?_
  intro I T hl
  have hc : coeffBits T (e+1) e ≤ overhead U q :=
    (ha hq hdim he T e).trans (Nat.pow_le_pow_right (by positivity) (by unfold U; omega))
  have hf : Fintype.card (Frequency (axes T (e+1) e)) ≤ 2^overhead U q := by
    rw [responses_eq]
    apply (responses_le _ _ _ _).trans
    apply Nat.pow_le_pow_right (by decide)
    refine (SphereGrid.response_le hq hd he).trans ?_
    have hh : b*ceilSqrt q ≤ overhead b q := by
      rw [overhead,← pow_mul,mul_comm]
      exact Nat.lt_two_pow_self.le
    exact hh.trans (Nat.pow_le_pow_right (by positivity) (by unfold U; omega))
  have hlmt := direct_limit hg C (Nat.le_of_lt_succ (mem_range.mp hj))
    (Nat.le_of_lt_succ (mem_range.mp hi)) T hl hc hf
  have hε : 0 ≤ 2+(j:ℚ)/(64*outer w M t) := by positivity
  unfold sampleCharge
  conv_rhs => rw [← card_univ,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro u _
  refine hv hq hr _ _ _ _ _ B _ _ _ _ _ _ I _ _ _ _ hlmt ?_ ?_ u
  · exact join_nonneg (join_nonneg hw (Modes.nonneg _ _ _ hε)) (row_nonneg _ _ _)
  · exact sample_summable S Q f _ _ _ _ _ _ _ _ _ _ C F w E x hε hs ht hu hx
end ECSolve.ShortBox.Window
