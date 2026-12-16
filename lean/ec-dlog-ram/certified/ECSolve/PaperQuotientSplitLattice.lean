import ECSolve.PaperQuotientSplitCells

namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Finset ShortBox Lifted Grid
variable {R : Type*} [CommRing R] {M A g m V D : ℕ} {t : R}
  {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]

abbrev Layout (σ κ : Type*) (m : ℕ) := (σ ⊕ (κ × Bool)) ≃ Fin m

variable (e : Layout σ κ m) (q : κ → Choice g)
  (u : σ → Rˣ) (a : σ → ℕ) (z : κ → Rˣ) (b : κ → ℕ)

def levels (i : Fin m) : ℕ := match e.symm i with
  | .inl _ => g
  | .inr (j,r) => depth (q j) r

omit [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ] in
theorem levels_le (i : Fin m) : levels e q i ≤ 2*g := by
  unfold levels
  rcases e.symm i with _ | ⟨j,r⟩
  · dsimp; omega
  · cases r <;> cases h : q j <;> simp [depth,h] <;> omega

def pack : ((σ → ℤ) × (κ → ℤ × ℤ)) ≃ Vec m where
  toFun p i := match e.symm i with
    | .inl j => p.1 j
    | .inr (j,false) => (p.2 j).1
    | .inr (j,true) => (p.2 j).2
  invFun x := (fun j => x (e (.inl j)),fun j => (x (e (.inr (j,false))),x (e (.inr (j,true)))))
  left_inv p := by simp
  right_inv x := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rcases j with j | ⟨j,_|_⟩ <;> simp

def th (t : R) (z : Rˣ) (b : ℕ) (i : ℤ) := Boxes.B t i * zp z ((b:ℤ)*i)

def lattice (M B : ℕ) (t : R) (s : Finset κ) (x : Vec m) :=
  (∏ i, th t (u i) (a i) ((pack e).symm x |>.1 i)) *
  ∏ j, cell B M t (z j) (b j) (j ∈ s) (q j) ((pack e).symm x |>.2 j)

def region (M : ℕ) :=
  (Fintype.piFinset (fun _ : σ => spanIdx M) ×ˢ
    Fintype.piFinset (fun j => domain M (b j) (q j))).image (pack e)

def radius (A m D : ℕ) := m*(margin (A^2+1) D+carry A (cutoff A m))^2

theorem lattice_support (ht : t^(M+1) = 0) (ha : 0 < A)
    (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2) (x : Vec m)
    (hn : lattice e q u a z b M (A^2+1) t ∅ x ≠ 0) :
    x ∈ region e q b M ∧ Covers A (radius A m D) (levels e q) x := by
  obtain ⟨⟨r,p⟩,rfl⟩ := (pack e).surjective x
  simp only [lattice,Equiv.symm_apply_apply] at hn
  have hr (i : σ) : Duplication.degree (r i) ≤ M := by
    by_contra! hh
    apply hn
    apply mul_eq_zero_of_left
    apply prod_eq_zero (mem_univ i)
    rw [th,B_quadratic]
    have hz := pow_eq_zero_of_le hh ht
    unfold Duplication.degree at hz
    rw [hz,mul_zero,zero_mul]
  have hp (j : κ) := cell_support ht (z j) (by positivity : 0 < A^2+1)
    (hb j) (hy j) hc (q j) (p j) (by
      intro hh
      apply hn
      apply mul_eq_zero_of_right
      apply prod_eq_zero (mem_univ j)
      simpa [cell] using hh)
  constructor
  · exact mem_image.mpr ⟨(r,p),mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => Slope.span_of_degree _ (hr i),
       Fintype.mem_piFinset.mpr fun j => (hp j).1⟩,rfl⟩
  apply covers_of_bound (D := margin (A^2+1) D) ha
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases j with j | ⟨j,_|_⟩ <;> simp only [pack,Equiv.coe_fn_mk,levels,Equiv.symm_apply_apply]
  · exact (Slope.short_degree (by positivity) (hr j) hc).trans
      (Nat.mul_le_mul_left _ (by unfold margin; omega))
  · exact (hp j).2.1
  · exact (hp j).2.2


omit [DecidableEq σ] in
theorem lattice_cancel (l : Level A m) (s : Finset κ) :
    Free.enumerate l V (2*g) (levels e q) (lattice e q u a z b M (A^2+1) t s) =
    Free.enumerate l V (2*g) (levels e q) (lattice e q u a z b M (A^2+1) t ∅) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih =>
    refine Eq.trans ?_ ih
    let C (i : κ) (x : Vec m) :=
      cell (A^2+1) M t (z i) (b i) (i ∈ s) (q i) ((pack e).symm x |>.2 i)
    let F (x : Vec m) := (∏ i, th t (u i) (a i) ((pack e).symm x |>.1 i)) *
      ∏ i ∈ univ.erase j, C i x
    have he (r : Finset κ) (hr : ∀ i, i ≠ j → (i ∈ r ↔ i ∈ s)) :
        lattice e q u a z b M (A^2+1) t r = fun x =>
        F x * cell (A^2+1) M t (z j) (b j) (j ∈ r) (q j) ((pack e).symm x |>.2 j) := by
      funext x
      unfold lattice F
      rw [← prod_erase_mul _ _ (mem_univ j),mul_assoc]
      congr 2
      refine prod_congr rfl fun i hi => ?_
      simp only [C,cell,hr i (mem_erase.mp hi).1]
    rw [he _ (fun i hi => by simp [hi]),he s (fun _ _ => Iff.rfl)]
    have hf (x : Vec m) : F (Free.flip (e (.inr (j,false))) x) = F x := by
      unfold F
      congr 1
      · simp [pack,Free.flip]
      refine prod_congr rfl fun i hi => ?_
      simp [C,pack,Free.flip,(mem_erase.mp hi).1.symm]
    cases h : q j with
    | none =>
      simp only [cell,mem_insert_self,hj,ite_true,ite_false]
      exact cancel l _ (e (.inr (j,false))) (e (.inr (j,true))) (by simp) t (z j) (b j) F hf
    | some j => simp only [cell]

theorem lattice_sum (l : Level A m) (ht : t^(M+1) = 0) (ha : 0 < A)
    (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2) :
    Free.enumerate l (radius A m D) (2*g) (levels e q)
      (lattice e q u a z b M (A^2+1) t univ) =
    (Free.mass l (2*g) (levels e q):R) * ((∏ i, theta M t (u i) (a i)) *
      ∏ j, ∑ p ∈ domain M (b j) (q j), cell (A^2+1) M t (z j) (b j) False (q j) p) := by
  have h := lattice_support e q u a z b ht ha hb hy hc
  rw [lattice_cancel,Free.assemble l _ (levels_le e q) (region e q b M) _
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)]
  rw [region,sum_image (pack e).injective.injOn,sum_product]
  unfold theta
  rw [prod_univ_sum (fun _ : σ => spanIdx M) (fun i l => Boxes.B t l * zp (u i) ((a i:ℤ)*l)),
    prod_univ_sum (fun j => domain M (b j) (q j)) (fun j => cell (A^2+1) M t (z j) (b j) False (q j))]
  simp only [lattice,th,Equiv.symm_apply_apply,cell,notMem_empty,ite_false]
  simp [sum_mul,mul_sum]
  rw [sum_comm]

end ECSolve.FineDigits.Signed
