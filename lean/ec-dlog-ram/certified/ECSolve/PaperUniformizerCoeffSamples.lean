import ECSolve.PaperUniformizerCoeffSetup

namespace ECSolve.FineDigits.Newton.Formula.Setup
open TraceRead ECIdentity Digits Scalar
variable {B a n c : ℕ}

def read (hb : 2 < B) (f : Word B a → Run ℤ) (x : Fin a → ℤ) : Run ℤ :=
  let z := tab (fun i => (⟨(⟨min (x i).toNat 2,lt_of_le_of_lt (min_le_right _ _) hb⟩ : Fin B),
    16⟩ : Run _))
  let y := f z.val
  ⟨y.val,z.cost+y.cost+4⟩

@[simp] theorem read_val (hb : 2 < B) (f : Word B a → Run ℤ) (x : Fin a → ℤ) :
    (read hb f x).val = sample hb (fun z => (f z).val) x := by
  simp [read,sample]

def stencil (hb : 2 < B) (f : Word B a → Run ℤ) (i : Index a) : Run ℤ :=
  let z := read hb f 0
  match i with
  | none => ⟨z.val,z.cost+3⟩
  | some (.inl i) =>
    let u := read hb f (step i)
    ⟨u.val-z.val,u.cost+z.cost+6⟩
  | some (.inr (i,j)) =>
    let u := read hb f (step i)
    let v := read hb f (step j)
    let r := read hb f (step i + step j)
    ⟨r.val+z.val-u.val-v.val,r.cost+z.cost+u.cost+v.cost+12⟩

@[simp] theorem stencil_val (hb : 2 < B) (f : Word B a → Run ℤ) (i : Index a) :
    (stencil hb f i).val = Newton.coeff (sample hb (fun z => (f z).val)) i := by
  rcases i with _|i|⟨i,j⟩ <;> simp [stencil,Newton.coeff,Scalar.Newton.second]

theorem stencil_cost (hb : 2 < B) (f : Word B a → Run ℤ) (hf : ∀ z, (f z).cost ≤ c)
    (i : Index a) : (stencil hb f i).cost ≤ 4*(tariff a 16+c+4)+12 := by
  have hr (x : Fin a → ℤ) : (read hb f x).cost ≤ tariff a 16+c+4 :=
    by
      unfold read
      dsimp only
      refine Nat.add_le_add_right (Nat.add_le_add ?_ (hf _)) 4
      apply tab_cost
      intro i; exact le_rfl
  have hz := hr 0
  rcases i with _|i|⟨i,j⟩
  · simp only [stencil]; omega
  · have := hr (step i)
    simp only [stencil]; omega
  · have := And.intro (hr (step i + step j)) (And.intro (hr (step i)) (hr (step j)))
    simp only [stencil]; omega

def aff (r : Index a → ℤ) (X : Fin a → Formula n) :=
  add (lit (r none)) (sigma (Equiv.refl _) fun i => mul (lit (r (some (.inl i)))) (X i))

def quadratic (r : Index a → ℤ) (X : Fin a → Formula n) :=
  add (aff r X) (sigma (Equiv.refl _) fun i => sigma (Equiv.refl _) fun j =>
    mul (lit (r (some (.inr (i,j)))))
      (if i = j then choose (X i) else if i < j then mul (X i) (X j) else lit 0))

def interpolate (hb : 2 < B) (f : Word B a → Run ℤ) (X : Fin a → Formula n)
    (quadraticMode : Bool) : Run (Formula n) :=
  let r := byOrder (order a) (stencil hb f)
  let u := if quadraticMode then quadratic r.val X else aff r.val X
  ⟨u,r.cost+32*(a+1)*(a+1)⟩

@[simp] theorem interpolate_val (hb : 2 < B) (f : Word B a → Run ℤ) (X : Fin a → Formula n)
    (b : Bool) :
    (interpolate hb f X b).val =
      if b then quad hb (fun z => (f z).val) X else affine hb (fun z => (f z).val) X := by
  simp only [interpolate,byOrder_val,stencil_val]
  rfl

def sampleCost (a c : ℕ) :=
  tariff (1+(a+a*a)) (4*(tariff a 16+c+4)+12)+32*(a+1)*(a+1)

theorem interpolate_cost (hb : 2 < B) (f : Word B a → Run ℤ) (X : Fin a → Formula n)
    (b : Bool) (hf : ∀ z, (f z).cost ≤ c) :
    (interpolate hb f X b).cost ≤ sampleCost a c :=
  Nat.add_le_add_right (byOrder_cost _ _ (stencil_cost hb f hf)) _

end ECSolve.FineDigits.Newton.Formula.Setup
