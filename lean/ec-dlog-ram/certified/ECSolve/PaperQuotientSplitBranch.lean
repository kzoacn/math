import ECSolve.PaperQuotientSplitLattice

namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Finset ShortBox Lifted Grid Joint Scales
variable {R : Type*} [CommRing R] {M A B g m h k D : ℕ} {t : R}

def total (B M : ℕ) (t : R) (z : Rˣ) (b : ℕ) (q : Choice g) :=
  ∑ p ∈ domain M b q, cell B M t z b False q p

def extraTheta (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) (q : Choice g) :=
  if q.isSome then theta M t z b else 1

theorem sep (ht : t^(M+1) = 0) (hM : 0 < M) (z : Rˣ) {b : ℕ}
    (hb : 0 < b) (B g : ℕ) :
    fourBoxes M t z b = ∑ q : Choice g, extraTheta M t z b q * total B M t z b q := by
  rw [signed_four ht hM z hb B g,Fintype.sum_option,sum_range,
    ← signed_geom t z hb M]
  simp only [extraTheta,Option.isSome_none,Bool.false_eq_true,ite_false,one_mul,
    Option.isSome_some,ite_true,total,geom_cell t z hb]
  simp only [domain,cell,sum_product,mul_sum]

abbrev Slots (h : ℕ) (q : Fin k → Choice g) := Fin h ⊕ {i : Fin k // (q i).isSome}

def join {α : Type*} (q : Fin k → Choice g) (u : Fin h → α) (z : Fin k → α) :
    Slots h q → α := Sum.elim u (fun i => z i.val)

variable (q : Fin k → Choice g) (u : Fin h → Rˣ) (z : Fin k → Rˣ) (b : Fin k → ℕ)

theorem joined (M : ℕ) (t : R) :
    (∏ i, theta M t (join q u z i) (join q (fun _ : Fin h => 1) b i)) =
    (∏ i, theta M t (u i) 1) * ∏ j, extraTheta M t (z j) (b j) (q j) := by
  rw [Fintype.prod_sum_type]
  congr 1
  unfold extraTheta
  rw [← prod_filter]
  exact (prod_subtype (p := fun j => (q j).isSome) (univ.filter fun j => (q j).isSome) (by simp) (fun j => theta M t (z j) (b j))).symm


def amplitude (B M : ℕ) (t : R) :=
  (∏ i, theta M t (u i) 1) * ∏ j, extraTheta M t (z j) (b j) (q j) *
    total B M t (z j) (b j) (q j)

theorem amplitude_sum (e : Layout (Slots h q) (Fin k) m) (l : Level A m)
    (ht : t^(M+1) = 0) (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2) :
    Free.enumerate l (radius A m D) (2*g) (levels e q)
      (lattice e q (join q u z) (join q (fun _ : Fin h => 1) b) z b M (A^2+1) t univ) =
    (Free.mass l (2*g) (levels e q):R) * amplitude q u z b (A^2+1) M t := by
  rw [lattice_sum _ _ _ _ _ _ _ ht ha hb hy hc,joined,amplitude,prod_mul_distrib,mul_assoc
    (∏ i, theta M t (u i) 1)]
  rfl

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {a : ℕ}
  (C : Bases R ι a) (v : Fin h → ι → ℤ) (w : Fin k → ι → ℤ)

def scale :=
  (∏ i, (thetaScale (v i) C.g C.U C.x C.y).val) *
    ∏ j, (quotientScale (b j) (w j) C.g C.U C.x C.y).val * C.lam⁻¹.val

theorem factors (ht : t^(M+1) = 0) (hM : 0 < M) (hl : C.lam.val = jacobi M t)
    (hb : ∀ j, 0 < b j) (B g : ℕ) :
    (∏ i, ordinary M t C (v i)) * (∏ j, quotient ht C (b j) (w j)) =
    scale b C v w * ∑ r : Fin k → Choice g,
      amplitude r (fun i => argument (v i) C.U) (fun j => argument (w j) C.U) b B M t := by
  have hq (j) : normalized ht (argument (w j) C.U) (b j) =
      (C.lam⁻¹).val * fourBoxes M t (argument (w j) C.U) (b j) := by
    apply C.lam.isUnit.mul_right_cancel
    rw [mul_right_comm (C.lam⁻¹).val,Units.inv_mul,one_mul,hl,normalized_mul_jacobi]
  simp only [ordinary,value,Joint.quotient,hq,scale,amplitude,prod_mul_distrib]
  simp_rw [fun j => sep ht hM (argument (w j) C.U) (hb j) B g]
  rw [Fintype.prod_sum (fun j q => extraTheta M t (argument (w j) C.U) (b j) q *
    total B M t (argument (w j) C.U) (b j) q)]
  simp only [prod_mul_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring


open ECIdentity.Uniqueness (cut)
open Expand Digits
attribute [local instance] Pullback.colOrder

variable {Y d n : ℕ} {L : Type*} [Field L] (T : Family.Data (Col a) L)
  (c : Edge.Label a → Lˣ) (ε : Degree.Signs a) (word : Word Y d)
  (forms : Pullback.Forms n a) (digits : Word n a)

theorem branch_amplitude (hY : Odd Y) (hM : 0 < M) (B g : ℕ) :
    let t := ((T.path ε).main (T.seed ε)).t
    let C := branchBases (T.path ε) (T.seed ε) c
    let tt := cut L M t
    let CC := Flatten.mapBases (cut L M) C
    cut L M ((heightPrefix T c word forms digits).2 ε) =
      ∑ l : Fin a, ∑ j : Edge.Step word, ∑ x ∈ box digits l,
        let b := Edge.multiplier word j.val
        let v := fun i => ordinaryForm word j.val forms i x
        let w := fun i => quotientForm word j.val forms i x
        scale b CC v w *
          (∑ q : Fin (Edge.quotientCount word j.val) → Choice g,
            amplitude q (fun i => argument (v i) CC.U) (fun i => argument (w i) CC.U)
              b B M tt) *
          Joint.external CC (fun i => externalForm word j.val forms 0 i x) := by
  intro t C tt CC
  have ht := ((T.path ε).main (T.seed ε)).ht
  have hl := path_lam (T.path ε) (T.seed ε) (liftUnits c ∘ Edge.label a)
  rw [branch_sep T c ε word forms digits hY hM B g]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  have hb (i) : 0 < Edge.multiplier word j.val i := (Edge.multiplier_bounds hY j.isLt i).1
  have h₀ : tt^(M+1) = 0 := by
    exact Uniqueness.cut_nilpotent t ht M
  have h₁ := Flatten.cut_lam ht C hl M
  dsimp only
  rw [← product_sep h₀ hM CC h₁ _ hb _ B g,factors _ _ _ _ h₀ hM h₁ hb B g]

end ECSolve.FineDigits.Signed
