import ECSolve.PaperQuotientSplitNewtonLayout
import ECSolve.PaperGridFourier

namespace ECSolve.FineDigits.Signed.Compress
open ShortBox Lifted Grid Newton.Formula Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication
open ECIdentity Scales Finset
variable {a m g n ℓ k : ℕ}

def basisQuad : Newton.Index n → Quad n
  | none => Quad.affine (Aff.const 1)
  | some (.inl i) => Quad.affine (Aff.coord i)
  | some (.inr (i,j)) =>
    if i = j then
      ((Quad.product (Aff.coord i) (Aff.coord i)).add
        ((Quad.affine (Aff.coord i)).scale (-1))).scale (1/2)
    else if i < j then Quad.product (Aff.coord i) (Aff.coord j)
    else Quad.affine (Aff.const 0)

theorem basisQuad_eq (x : Lattice n) (i : Newton.Index n) :
    (basisQuad i).eval (embed x) = (Newton.basis x i:ℝ) := by
  rcases i with _|i
  · simp [basisQuad,Newton.basis]
  rcases i with i|⟨i,j⟩
  · simp [basisQuad,Newton.basis,embed]
  simp only [basisQuad,Newton.basis]
  split
  · have he : 2*(chooseTwo (x i):ℝ) = (x i:ℝ)^2 - (x i:ℝ) := by
      exact_mod_cast twice_chooseTwo (x i)
    simp [embed]
    linarith
  split <;> simp [embed]

def exponent (H : ℕ) (x : Lattice n) (i : Newton.Index n × Bool) : ℤ :=
  if i.2 then Newton.basis x i.1 + (H^2+2:ℕ) else (H^2+2:ℕ)

def exponentQuad (H : ℕ) (i : Newton.Index n × Bool) : Quad n :=
  let t := Quad.affine (Aff.const (H^2+2:ℕ))
  if i.2 then (basisQuad i.1).add t else t

theorem exponentQuad_eq (H : ℕ) (x : Lattice n) (i : Newton.Index n × Bool) :
    (exponentQuad H i).eval (embed x) = (exponent H x i:ℝ) := by
  cases i with
  | mk j b => cases b <;> simp [exponentQuad,exponent,basisQuad_eq]

theorem exponent_eq {H : ℕ} {x : Lattice n} (hx : ∀ i, (x i).natAbs ≤ H)
    (i : Newton.Index n × Bool) :
    0 < exponent H x i ∧ (exponent H x i).toNat = Newton.power H x i := by
  have hi := Newton.basis_bound hx i.1
  unfold exponent Newton.power
  split <;> constructor <;> omega


def exponents (H : ℕ) (v : Variables a m (2*g)) (i : SlotsFor a m g) :=
  exponent H ((equiv a m (2*g)).symm v) i.2

def phase [Fact ℓ.Prime] (H : ℕ) (o : Fin k ≃ SlotsFor a m g)
    (b : SlotsFor a m g → ZMod ℓ) : Quad (axes a m (2*g)) :=
  Quad.sum fun j => (exponentQuad H (o j).2).scale (Scalar.Domain.logs b (o j))

theorem phase_eq [Fact ℓ.Prime] (H : ℕ) (o : Fin k ≃ SlotsFor a m g)
    (b : SlotsFor a m g → ZMod ℓ) (x : Lattice (axes a m (2*g))) :
    (phase H o b).eval (embed x) =
      (Weighted.logPhase b (exponents H) (equiv a m (2*g) x):ℝ) := by
  rw [phase,Quad.eval_sum,Weighted.logPhase,← o.sum_comp]
  simp [exponents,exponentQuad_eq]

end ECSolve.FineDigits.Signed.Compress
