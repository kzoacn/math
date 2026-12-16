import ECSolve.PaperUniformizerCoeffMonomial

namespace ECSolve.FineDigits.Newton.Formula
open ShortBox.Lifted.Grid Signed ECIdentity Joint Boxes Scales ExplicitPowers Finset Digits
variable {m g n h k B a d Y : ℕ} {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
theorem all_degree_eq (o : Fin d ≃ ι) (b : Fin k → ℕ) (v : Fin h → ι → Formula n)
    (w : Fin k → ι → Formula n) (Q : Fin a → Formula n) (l : Fin h → Formula n)
    (r : Fin k → Piece n) (x : Fin n → ℤ) :
    eval x (all o b v w Q l r none) = totalDegree l r x := by
  simp only [all,eval,sigma_eval,totalDegree]
  rfl

def signedValue (C : Bases R ι a) (t : R) (f : Option (Tag ι a) → Formula n)
    (x : Fin n → ℤ) :=
  t^(eval x (f none)).toNat * mon C (fun i => eval x (f (some i)))

theorem term_eq (q : Fin k → Choice g) (L : Layout (Slots h q) (Fin k) m) (A : ℕ)
    (e : Axis m (2*g) → Fin n) (b : Fin k → ℕ) (M : ℕ) (p : Point m (2*g))
    (C : Bases R ι a) (t : R) (hB : 0 < B) (x : Fin n → ℤ)
    (hx : ∀ i, x (e i) = flat (high p) i)
    (o : Fin d ≃ ι) (v : Fin h → ι → Formula n) (w : Fin k → ι → Formula n)
    (Q : Fin a → Formula n) :
    let u := fun i j => eval x (v i j)
    let r := fun i j => eval x (w i j)
    let y := fun i => argument (u i) C.U
    let z := fun i => argument (r i) C.U
    let l := gridOrd q L A e (parity p)
    let f := gridPiece q L A e (parity p)
    Signed.scale b C u r * lattice L q (Signed.join q y z)
      (Signed.join q (fun _ : Fin h => 1) b) z b M B t univ (output A (levels L q) p) *
      (∏ i, C.c i ^ eval x (Q i)).val =
      gates q L A b M B p * signedValue C t (all o b v w Q l f) x := by
  intro u r y z l f
  rw [lattice_mono q L A e b M B p y z t hB x hx,signedValue,all_mon,all_degree_eq]
  simp only [Signed.scale,u,r,l,f,y,z,Units.val_mul,prod_mul_distrib,zp]
  ring

attribute [local instance] Pullback.colOrder
variable (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms B a)
  (q : Fin (Edge.quotientCount w j.val) → Choice g)
  (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m)
  (A : ℕ)

def gridVector (hb : 2 < B) (s : Coset m (2*g)) :=
  explicit hb w j v (digitLabels a m (2*g))
    (gridOrd q L A (gridLabels a m (2*g)) (offset s))
    (gridPiece q L A (gridLabels a m (2*g)) (offset s))

theorem gridVector_poly (hb : 2 < B) (s : Coset m (2*g)) (i : Option (Edge.Tag a)) :
    Degree 2 (gridVector w j v q L A hb s i) := by
  have hs := grid_poly q L A (gridLabels a m (2*g)) (offset s)
  exact explicit_poly _ _ _ _ _ _ _ (fun _ => Poly.coord _) hs.1 hs.2 i

theorem gridVector_eq (hb : 2 < B) {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (z : Word B a) (p : Point m (2*g)) (M : ℕ) (C : Bases R (Col a) (Edge.labelCount a))
    (t : R) :
    let b := Expand.mult w j
    let u := fun i => ordinaryForm w j.val v (Expand.ordPerm w j i) z
    let r := fun i => quotientForm w j.val v (Expand.quoPerm w j i) z
    let y := fun i => argument (u i) C.U
    let z' := fun i => argument (r i) C.U
    Signed.scale b C u r * lattice L q (Signed.join q y z')
      (Signed.join q (fun _ : Fin (Edge.ordinaryCount w j.val) => 1) b)
      z' b M (A^2+1) t univ (output A (levels L q) p) *
      (∏ i, C.c i ^ externalForm w j.val v 0 (Expand.extPerm a i) z).val =
      gates q L A b M (A^2+1) p *
        signedValue C t (gridVector w j v q L A hb (residue p)) (assignment z p) := by
  intro b u r y z'
  let X := digitLabels a m (2*g)
  obtain ⟨ho,hr,hq⟩ := digits_eval hb hv j.isLt X _ z (assignment_digit z p)
  obtain ⟨h₁,h₂,h₃⟩ := reindex hb w j v X
  have he := term_eq q L A (gridLabels a m (2*g)) b M p C t (Nat.succ_pos (A^2))
    (assignment z p) (assignment_grid z p) (Expand.colOrder a) (explicitOrd hb w j v X)
    (explicitQuo hb w j v X) (explicitExt hb w j v X)
  have eo i r : eval (assignment z p) (explicitOrd hb w j v X i r) = u i r := by
    rw [h₁]; exact ho _ _
  have er i s : eval (assignment z p) (explicitQuo hb w j v X i s) = r i s := by
    rw [h₂]; exact hr _ _
  have eq i : eval (assignment z p) (explicitExt hb w j v X i) =
      externalForm w j.val v 0 (Expand.extPerm a i) z := by rw [h₃,hq]
  simp only [eo,er,eq] at he
  rw [gridVector,offset_eq]
  exact he

end ECSolve.FineDigits.Newton.Formula
