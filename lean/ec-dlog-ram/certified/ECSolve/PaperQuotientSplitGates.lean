import ECSolve.PaperQuotientSplitCombined
import ECSolve.PaperUniformizerCoeffMonomial

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Boxes Newton.Formula
variable {A M g m h k D a n : ℕ} {R : Type*} [CommRing R]

theorem gate_cast (B M b : ℕ) (q : Choice g) (p : ℤ × ℤ) :
    ((gate B M b q p : ℤ) : R) = gate B M b q p := by
  cases q <;> simp [gate,band,Signed.half,apply_ite (Int.cast : ℤ → R)]

theorem gate_small (B M b : ℕ) (q : Choice g) (p : ℤ × ℤ) :
    (gate B M b q p : ℤ).natAbs ≤ 1 := by
  cases q <;> simp only [gate,band,Signed.half] <;> split_ifs <;> decide

variable (q : Fin k → Choice g) (b : Fin k → ℕ) (e : Layout (Slots h q) (Fin k) m)
    (B : Presentation) (u : Fin h → (PowerSeries B.K)ˣ)
    (z : Fin k → (PowerSeries B.K)ˣ) (l : Level A m) (t : PowerSeries B.K)
    (d : Digits.Word n a)

def multiplier (A M : ℕ) (p : Grid.Point m (2*g)) : ℤ :=
  gates q e A b M (A^2+1) p

theorem multiplier_bound (p : Grid.Point m (2*g)) :
    (Grid.coeff l p * multiplier q b e A M p).natAbs ≤ (Grid.coeff l p).natAbs := by
  rw [Int.natAbs_mul,multiplier,gates,Int.natAbs_prod]
  exact (Nat.mul_le_mul_left _ (show _ ≤ 1 from
    prod_le_one (fun _ _ => gate_small _ _ _ _ _))).trans_eq (Nat.mul_one _)

def powersAt (M : ℕ) (p : Grid.Point m (2*g)) :=
  let N := Free.mass l (2*g) (levels e q)
  let U := unitJet B N M ∘ u
  let Z := unitJet B N M ∘ z
  let T := cut _ M (series B N t)
  let x := assignment d p
  let L := gridOrd q e A (gridLabels a m (2*g)) (parity p)
  let r := gridPiece q e A (gridLabels a m (2*g)) (parity p)
  T^(totalDegree L r x).toNat *
    (∏ i, zp (-1:(Jet (RingAt B N) M)ˣ) (eval x (L i)) * zp (U i) (eval x (L i))) *
    ∏ j, zp (-1:(Jet (RingAt B N) M)ˣ) (eval x (r j).sign) * zp (Z j) (eval x ((r j).argument (b j)))

theorem combined_eq (p : Grid.Point m (2*g)) :
    combined q b e B u z l t M p = (multiplier q b e A M p : Jet (RingAt B
      (Free.mass l (2*g) (levels e q))) M) * powersAt q b e B u z l t d M p := by
  let N := Free.mass l (2*g) (levels e q)
  have he := lattice_mono q e A (gridLabels a m (2*g)) b M (A^2+1) p
    (unitJet B N M ∘ u) (unitJet B N M ∘ z) (cut _ M (series B N t))
    (by positivity) (assignment d p) (assignment_grid d p)
  exact he.trans (by simp only [multiplier,gates,Int.cast_prod,gate_cast,powersAt,N,mul_assoc])

end ECSolve.FineDigits.Signed
