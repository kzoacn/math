import ECSolve.PaperQuotientSplitSamples

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Primary ShortBox Teich Lifted Grid Finset Polynomial Uniqueness
variable {A M g m h k D : ℕ} {R : Type*} [CommRing R]

def guard (M B b : ℕ) (q : Choice g) (s : Bool) (p : ℤ × ℤ) : Bool :=
  match q with
  | none => decide (p.1 % 2 = 1 ∧ (b:ℤ)*halfIndex p.1 ≤ p.2)
  | some j =>
    let i := if s then j.val else j.val+1
    if i ≤ g then slope B M i p.1 p.2 else decide (p.2 < 0)

def rawPiece (t : R) (z : Rˣ) (q : Choice g) (s : Bool) (p : ℤ × ℤ) :=
  match q with
  | none => Boxes.B t (halfIndex p.1) * zp z p.2
  | some _ => if s then mono t z p.1 p.2 else -mono t z p.1 p.2

theorem guard_eq (M B : ℕ) (t : R) (z : Rˣ) (b : ℕ) (q : Choice g) (s : Bool) (p : ℤ × ℤ) :
    piece M B t z b q s p = if guard M B b q s p then rawPiece t z q s p else 0 := by
  cases q <;> cases s <;> simp [piece,guard,rawPiece,full,geomPiece,half,ite_and]
  split_ifs <;> simp

variable (q : Fin k → Choice g) (b : Fin k → ℕ) (e : Layout (Slots h q) (Fin k) m)

abbrev Node (k m g : ℕ) := (Fin k → Bool) × Grid.Point m (2*g)

def nodes (A M D : ℕ) :=
  ((Fintype.piFinset fun j => signs (q j)) ×ˢ
   Free.space A (radius A m D) (2*g) (levels e q)).filter fun y =>
    ∀ j, guard M (A^2+1) (b j) (q j) (y.1 j)
      ((pack e).symm (output A (levels e q) y.2) |>.2 j)

def valueAt (A : ℕ) (u : Fin h → Rˣ) (z : Fin k → Rˣ) (t : R) (y : Node k m g) :=
  let x := (pack e).symm (output A (levels e q) y.2)
  (∏ i, th t (join q u z i) (join q (fun _ : Fin h => 1) b i) (x.1 i)) *
    ∏ j, rawPiece t (z j) (q j) (y.1 j) (x.2 j)

theorem guarded_sum (l : Level A m) (u : Fin h → Rˣ) (z : Fin k → Rˣ) {t : R}
    (ht : t^(M+1) = 0) (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2) :
    (∑ y ∈ nodes q b e A M D, (Grid.coeff l y.2:R) * valueAt q b e A u z t y) =
      (Free.mass l (2*g) (levels e q):R) * amplitude q u z b (A^2+1) M t := by
  rw [← separated_sum q u z b e l ht ha hb hy hc,nodes,sum_filter,sum_product]
  refine sum_congr rfl fun s _ => sum_congr rfl fun p _ => ?_
  simp only [separated,guard_eq,valueAt]
  split
  next h => simp [h]
  next h =>
    push Not at h
    obtain ⟨j,hj⟩ := h
    symm
    apply mul_eq_zero_of_right
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)


def nodeWeight (l : Level A m) (y : Node k m g) := Grid.coeff l y.2

variable (B : Presentation) (u : Fin h → (PowerSeries B.K)ˣ)
    (z : Fin k → (PowerSeries B.K)ˣ) (l : Level A m) (t : PowerSeries B.K)

def nodeTerm (M : ℕ) (y : Node k m g) :=
  let N := Free.mass l (2*g) (levels e q)
  valueAt q b e A (unitJet B N M ∘ u) (unitJet B N M ∘ z) (cut _ M (series B N t)) y

theorem samples_amplitude (ht : t.constantCoeff = 0)
    (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2)
    (P : Fin (M+1) → Node k m g → ℤ[X]) {r W R : ℕ} (S : Finset ℕ)
    (v : Fin (M+1) → ∀ ℓ, ZMod ℓ → ZMod ℓ)
    (hs : ∀ ℓ ∈ S, ℓ.Prime) (hcard : budget (nodes q b e A M D).card W R + 4 ≤ S.card)
    (hd : ∀ ℓ ∈ S, r < ℓ)
    (hp : ∀ i, ∀ y ∈ nodes q b e A M D, (P i y).natDegree ≤ r)
    (hw : ∀ y ∈ nodes q b e A M D, (nodeWeight l y).natAbs ≤ W)
    (hr : ∀ i, ∀ y ∈ nodes q b e A M D, Reassembly.size (P i y) ≤ R)
    (hv : ∀ i, ∀ ℓ ∈ S, ∀ x, v i ℓ x = sampled (nodes q b e A M D) (nodeWeight l) P i x)
    (hP : ∀ i, ∀ y ∈ nodes q b e A M D,
      proj B (Free.mass l (2*g) (levels e q)) (P i y) =
        jetCoeff B i (nodeTerm q b e B u z l t M y)) :
    sampledJet B (Free.mass l (2*g) (levels e q)) M r S v =
      amplitude q (TateAddition.unitMap (cut B.K M) ∘ u)
        (TateAddition.unitMap (cut B.K M) ∘ z) b (A^2+1) M (cut B.K M t) := by
  let N := Free.mass l (2*g) (levels e q)
  have ht' : (series B N t).constantCoeff = 0 := by
    rw [series,PowerSeries.constantCoeff_mk,PowerSeries.coeff_zero_eq_constantCoeff,ht,map_zero]
  let a := amplitude q (unitJet B N M ∘ u) (unitJet B N M ∘ z) b (A^2+1) M
    (cut _ M (series B N t))
  trans jetDown B N M a
  · refine samples_exact B _ _ P S v hs hcard hd hp hw hr hv (Free.mass_pos l _) a ?_
    intro i
    unfold a
    rw [← guarded_sum q b e l _ _ (cut_nilpotent _ ht' M) ha hb hy hc,map_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [hP i y hy,← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul]
    rfl
  · have he : jetDown B N M (cut _ M (series B N t)) = cut B.K M t :=
      congrArg (cut B.K M) (down_series B N t)
    unfold a
    rw [map_amplitude,he]
    congr 1 <;> funext j <;> exact down_unit B N M _


def nodePoly (M : ℕ) (i : Fin (M+1)) (y : Node k m g) :=
  reprPoly B (Free.mass l (2*g) (levels e q)) (jetCoeff B i (nodeTerm q b e B u z l t M y))

def nodeSamples (M D : ℕ) (i : Fin (M+1)) (ℓ : ℕ) (x : ZMod ℓ) :=
  sampled (nodes q b e A M D) (nodeWeight l) (nodePoly q b e B u z l t M) i x

def nodeBudget (M D : ℕ) :=
  let s := nodes q b e A M D
  budget s.card (s.sup fun y => (nodeWeight l y).natAbs)
    (B.degree * precision B (Free.mass l (2*g) (levels e q))) + 4

theorem nodeSamples_eq (ht : t.constantCoeff = 0)
    (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2)
    (S : Finset ℕ) (hs : ∀ ℓ ∈ S, ℓ.Prime)
    (hcard : nodeBudget q b e B l M D ≤ S.card)
    (hd : ∀ ℓ ∈ S, B.degree-1 < ℓ) :
    sampledJet B (Free.mass l (2*g) (levels e q)) M (B.degree-1) S
      (nodeSamples q b e B u z l t M D) = readJet B q u z b e l t M D := by
  rw [readJet_eq _ _ _ _ _ _ _ ht ha hb hy hc]
  exact samples_amplitude q b e B u z l t ht ha hb hy hc
    (nodePoly q b e B u z l t M) S _ hs hcard hd
    (fun _ _ _ => Nat.le_sub_one_of_lt (compact_degree _ _ _))
    (fun _ hy => le_sup (f := fun y => (nodeWeight l y).natAbs) hy)
    (fun _ _ _ => compact_size _ _ _) (fun _ _ _ _ => rfl)
    (fun _ _ _ => proj_repr _ _ _)

end ECSolve.FineDigits.Signed
