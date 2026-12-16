import ECSolve.PaperWindowRestricted
import ECSolve.PaperBranchCost

/-! Direct rational enumeration of the signed interval branches.
The remaining terminal squared radius decreases as coordinates are
chosen. The executable contains no complex schedule or equality casts. -/
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Damping Windows Finset
open ECIdentity.ShortWindow
open ECIdentity.HalfGrid (Choices)
variable {m n l d N : ℕ}

def firstCoord (m : ℕ) : (Σ _ : ℤ, Vec m) ↪ Vec (m+1) where
  toFun x := Fin.cons x.1 x.2
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have h1 : i = j := by simpa using congrFun h 0
    have h2 : x = y := funext fun i => by simpa using congrFun h i.succ
    rw [h1,h2]

def leaves : (m : ℕ) → ℤ → Finset (Vec m)
  | 0,D => if 0 ≤ D then {0} else ∅
  | m+1,D =>
    (((Icc (0:ℤ) D.toNat.sqrt).filter (fun i => i^2 ≤ D)).sigma fun i =>
      leaves m (D-i^2)).map (firstCoord m)

theorem leaves_eq (m : ℕ) (D : ℤ) : leaves m D = terminalPoints (Fin m) D := by
  induction m generalizing D with
  | zero =>
    ext x
    rw [mem_terminal,leaves]
    split <;> simp [*,Subsingleton.elim x 0]
  | succ m ih =>
    ext x
    rw [leaves,mem_map,mem_terminal,Fin.sum_univ_succ]
    constructor
    · rintro ⟨⟨i,y⟩,h,rfl⟩
      rw [mem_sigma,mem_filter,mem_Icc,ih,mem_terminal] at h
      exact ⟨fun j => Fin.cases h.1.1.1 h.2.1 j, (le_sub_iff_add_le'.mp h.2.2)⟩
    · rintro ⟨hx,hs⟩
      have hh : x 0 ^ 2 ≤ D := (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => sq_nonneg _)).trans hs
      refine ⟨⟨x 0,Fin.tail x⟩,?_,Fin.cons_self_tail _⟩
      rw [mem_sigma,mem_filter,mem_Icc,ih,mem_terminal]
      have hu : (x 0).toNat ≤ D.toNat.sqrt := by
        apply Nat.le_sqrt.mpr
        rw [← Int.toNat_mul (hx 0) (hx 0),← sq]
        exact Int.toNat_le_toNat hh
      exact ⟨⟨⟨hx 0,Int.toNat_le.mp hu⟩,hh⟩,
        fun i => hx i.succ,le_sub_iff_add_le'.mpr hs⟩

def foldTrees {α : Type} [AddCommMonoid α] :
    (n e : ℕ) → (Tree m n → α) → α
  | 0,e,f => ∑ y ∈ leaves m ((m:ℤ)*(2^e)^2), f (.point y)
  | n+1,e,f =>
    ∑ I ∈ Expansion.masks m, ∑ J ∈ I.powerset,
      foldTrees n (advance e) (fun t => f (.step I J t))

theorem foldTrees_eq {α : Type} [AddCommMonoid α] (n e : ℕ) (f : Tree m n → α) :
    foldTrees n e f =
      ∑ i ∈ (Expansion.expand (build ℂ m n e)).indices, f (compile n e i) := by
  induction n generalizing e with
  | zero =>
    rw [foldTrees,leaves_eq]
    rfl
  | succ n ih =>
    rw [foldTrees]
    change _ = ∑ i ∈ (Expansion.masks m).sigma (fun I => I.powerset ×ˢ
      (Expansion.expand (build ℂ m n (advance e))).indices), f (compile (n+1) e i)
    rw [sum_sigma]
    refine sum_congr rfl fun I _ => ?_
    rw [sum_product]
    exact sum_congr rfl fun J _ => ih _ _

def treeDepth (e : ℕ) := 2*Nat.clog 2 (e+1)

def foldBranches {α : Type} [AddCommMonoid α] (e : ℕ)
    (f : Expansion.Mask m → Tree m (treeDepth e) → α) : α :=
  ∑ I ∈ Expansion.masks m, foldTrees (treeDepth e) (e+1) (f I)

theorem foldBranches_eq {α : Type} [AddCommMonoid α] (e : ℕ)
    (f : Expansion.Mask m → Tree m (treeDepth e) → α) (a b : Vec m) :
    foldBranches e f =
      ∑ i ∈ ((Expansion.expand (build ℂ m (treeDepth e) (e+1))).intervals a b).indices,
        f i.1 (compile (treeDepth e) (e+1) i.2) := by
  simp only [foldBranches,Expansion.intervals,sum_product,foldTrees_eq]

theorem foldBranches_count (d e : ℕ) :
    foldBranches (m := d+d) e (fun _ _ => 1) ≤ 2^Endpoint.pathBits d e := by
  rw [foldBranches_eq _ _ (Endpoint.lower d 0) (Endpoint.upper d 0 0)]
  simp only [sum_const,smul_eq_mul,mul_one,treeDepth]
  rw [branch_eq d e 0 0,Endpoint.branches,Expansion.interval_size]
  exact (scheduled d e).2

theorem transport_sum {P T : Expansion (d+d)} (h : P = T) (f : P.ι → ℚ × ℚ) :
    ∑ i ∈ T.indices, transport h f i = ∑ i ∈ P.indices, f i := by
  subst T
  rfl

variable {L : Fin d → ℕ} (c : Choices L) (S : Squares l N) (Q : Quad l)
  (F : Row l d) (w : Fin d → Interval)

def direct (e r l₀ l₁ A t j i : ℕ) (b : Fin d → Bool) :=
  let n := treeDepth e
  let k := span (d+d) n
  let rows := modeRows (l := l) n
    (fun h => extendAff k (leftRow (normalized F w h) (c h)))
    (fun h => extendAff k (rightRow (normalized F w h) (c h)))
  foldBranches (m := d+d) e fun I T =>
    treeCall (extendSquares k S) (extendQuad k (signPhase c Q))
      (2+(j:ℚ)/(64*l₀)) (8*r) (A+i) b rows (e+1) e
      (Endpoint.lower d (8*r*r)) (Endpoint.upper d (8*r*r) (A+i))
      (headRow (d+d) n l) (tailRows (d+d) n l) T I (budget (d := d) e l₀ l₁ A) t

theorem direct_eq (e r l₀ l₁ A t j i : ℕ) (b : Fin d → Bool) :
    direct c S Q F w e r l₀ l₁ A t j i b =
      ∑ k ∈ (Endpoint.branches (schedule d e) (8*r*r) (A+i)).indices,
        answers c S Q F w e r l₀ l₁ A t j i b k := by
  unfold answers
  rw [transport_sum]
  unfold direct
  dsimp only
  rw [foldBranches_eq _ _ (Endpoint.lower d (8*r*r)) (Endpoint.upper d (8*r*r) (A+i))]
  rfl

def execute (M t : ℕ) :=
  collect (J := scales w M t) (outer w M t) (inner w M t) (first w M t)
    fun c => direct c S Q F w (exponent w M t) (radius w M t) (outer w M t)
      (inner w M t) (first w M t) t

theorem execute_eq (M t : ℕ) : execute S Q F w M t = estimate S Q F w M t := by
  unfold execute estimate
  congr 1
  funext c j i b
  exact direct_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem execute_error {Z : Type} (E : Lattice l ≃ Z) (u : Z → ℂ)
    (x : Z → Fin d → ℤ) (M t : ℕ)
    (hs : Summable fun j => ‖u j‖) (hr : ∑' j, ‖u j‖ ≤ 2^t)
    (hw : ∀ j, 0 ≤ S.weight j)
    (hu : ∀ v, u (E v) = factor (S.energy (embed v)) (Q.eval (embed v)))
    (hx : ∀ v j, (F j).eval (embed v) = x (E v) j) :
    ‖toC (execute S Q F w M t) - restricted w x u‖ ≤ 1/(2:ℝ)^M := by
  rw [execute_eq]
  exact estimate_error E S Q F w u x M t hs hr hw hu hx

def treeCalls (M t : ℕ) :=
  ∑ _ : Choices (scales w M t), ∑ _ ∈ range (outer w M t+1),
    ∑ _ ∈ range (inner w M t+1), ∑ _ : Fin d → Bool,
      foldBranches (m := d+d) (exponent w M t) (fun _ _ => (1:ℕ))

theorem treeCalls_eq (M t : ℕ) :
    treeCalls w M t = PaperRate.queries (schedule d (exponent w M t))
      (scales w M t) (radius w M t) (outer w M t) (inner w M t) (first w M t) := by
  unfold treeCalls PaperRate.queries
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun _ _ => ?_
  let J := 8*radius w M t*radius w M t
  rw [foldBranches_eq _ _ (Endpoint.lower d J) (Endpoint.upper d J (first w M t+i)),
    sum_const,smul_eq_mul,mul_one,treeDepth,branch_eq]

theorem treeCalls_le (M t : ℕ) :
    treeCalls w M t ≤ Fintype.card (Choices (scales w M t)) *
      ((outer w M t+1)*((inner w M t+1)*(2^d*2^Endpoint.pathBits d (exponent w M t)))) := by
  simp only [treeCalls,sum_const,card_univ,card_range,smul_eq_mul,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (foldBranches_count d _))))

end ECSolve.ShortBox.Window
