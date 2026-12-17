import ECSolve.PaperQuotientSplitNewtonSigned
import ECSolve.PaperLLLAssemble
import ECSolve.PaperGridDamping

namespace ECSolve.FineDigits.Signed.Compress
open ShortBox Lifted Grid Newton.Formula Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication
variable {a m g n : ℕ}

abbrev Variables (a m g : ℕ) := (Fin a → ℤ) × Grid.Point m g

def unflat (v : Grid.Axis m g → ℤ) : Grid.Point m g :=
  (fun j => (fun i => v (.inl (j,false,i)), fun i => v (.inl (j,true,i))),
    fun i => v (.inr i))

@[simp] theorem flat_unflat (v : Grid.Axis m g → ℤ) (i : Grid.Axis m g) :
    flat (unflat v) i = v i := by
  rcases i with ⟨_,_|_,_⟩|_ <;> rfl

def inflate (c : Coset m g) (p : Grid.Point m g) :=
  unflat (fun i => 2*flat p i + (c i).toNat)

@[simp] theorem inflate_high (p : Grid.Point m g) :
    inflate (residue p) (high p) = p := by
  apply flat_inj
  funext i
  simp only [inflate,flat_unflat,high,flat_remap,Newton.Formula.residue]
  by_cases h : flat p i % 2 = 1 <;> simp [h] <;> omega

@[simp] theorem high_inflate (c : Coset m g) (p : Grid.Point m g) :
    high (inflate c p) = p := by
  apply flat_inj
  funext i
  simp only [inflate,flat_unflat,high,flat_remap]
  cases c i <;> simp
  omega

@[simp] theorem residue_inflate (c : Coset m g) (p : Grid.Point m g) :
    residue (inflate c p) = c := by
  funext i
  simp only [inflate,flat_unflat,Newton.Formula.residue]
  cases c i <;> simp

def equiv (a m g : ℕ) : Lattice (axes a m g) ≃ Variables a m g where
  toFun x := (fun i => x ((labels a m g).symm (.inl i)),
    unflat fun i => x ((labels a m g).symm (.inr i)))
  invFun v := Sum.elim v.1 (flat v.2) ∘ labels a m g
  left_inv x := by
    funext i
    obtain ⟨j,rfl⟩ := (labels a m g).symm.surjective i
    cases j <;> simp
  right_inv v := by
    refine Prod.ext (by simp) (flat_inj ?_)
    funext i
    simp

def digitRow (a m g : ℕ) (i : Fin a) : Aff (axes a m g) :=
  Aff.coord ((labels a m g).symm (.inl i))

def gridRow (a : ℕ) (c : Coset m g) (i : Grid.Axis m g) : Aff (axes a m g) :=
  ((Aff.coord ((labels a m g).symm (.inr i))).scale 2).add (Aff.const (c i).toNat)

theorem digitRow_eq (x : Lattice (axes a m g)) (i : Fin a) :
    (digitRow a m g i).eval (embed x) = ((equiv a m g x).1 i:ℝ) := by
  rw [digitRow,Aff.eval_coord]
  rfl

theorem gridRow_eq (x : Lattice (axes a m g)) (c : Coset m g) (i : Grid.Axis m g) :
    (gridRow a c i).eval (embed x) =
      (flat (inflate c (equiv a m g x).2) i:ℝ) := by
  simp [gridRow,inflate,equiv,embed]

def outputRow (A : ℕ) : {g : ℕ} → (Fin m → ℕ) → (Grid.Axis m g → Aff n) → Fin m → Aff n
  | 0, _, f, i => f (.inr i)
  | _+1, d, f, i =>
    let t := outputRow A (Grid.lower d)
      (Sum.elim (fun p => f (.inl (p.1.succ,p.2))) (fun j => f (.inr j))) i
    if d i = 0 then t else
      ((f (.inl (0,false,i))).add ((f (.inl (0,true,i))).scale A)).add
        (t.scale ((A:ℚ)^2+1))

theorem outputRow_eq (A : ℕ) (x : Lattice n) (p : Grid.Point m g) (d : Fin m → ℕ)
    (f : Grid.Axis m g → Aff n) (hf : ∀ i, (f i).eval (embed x) = (flat p i:ℝ)) (i : Fin m) :
    (outputRow A d f i).eval (embed x) = (output A d p i:ℝ) := by
  induction g generalizing d with
  | zero => exact hf (.inr i)
  | succ g ih =>
    let t : Grid.Axis m g → Aff n :=
      Sum.elim (fun p => f (.inl (p.1.succ,p.2))) (fun j => f (.inr j))
    have ht (j) : (t j).eval (embed x) = (flat (Grid.tail p) j:ℝ) := by
      rcases j with ⟨j,b,k⟩ | k
      · cases b <;> exact hf _
      · exact hf (.inr k)
    have he := ih (Grid.tail p) (Grid.lower d) t ht
    rw [outputRow,output]
    unfold Grid.join
    dsimp only
    split
    · exact he
    · simp only [Aff.eval_add,Aff.eval_scale,hf,flat,Rat.cast_natCast,
      Rat.cast_add,Rat.cast_pow,Rat.cast_one,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      Int.cast_pow,Int.cast_one]
      rw [he]

end ECSolve.FineDigits.Signed.Compress
