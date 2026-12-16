import ECSolve.PaperThetaLaw

/-! Fixed signed branches for §7.1. Each branch keeps the shell variables
inside its sum. Its index is independent of the input vector. -/
namespace ECSolve.ShortBox
open Finset ECIdentity.ShortWindow
variable {m : ℕ} {W : ℤ}

structure Expansion (m : ℕ) where
  ι : Type
  indices : Finset ι
  value : ι → Vec m → ℂ

namespace Expansion
def sumAt (p : Expansion m) (X : Vec m) := ∑ i ∈ p.indices, p.value i X

abbrev Mask (m : ℕ) := Finset (Fin m)
def masks (m : ℕ) := (univ : Mask m).powerset

def step (l : Layer ℂ m W) (p : Expansion m) : Expansion m where
  ι := Σ _ : Mask m, Mask m × p.ι
  indices := (masks m).sigma fun I => I.powerset ×ˢ p.indices
  value a X :=
    if (∑ i ∈ a.1, (X i)^2) ≤ (l.A^2+1)*l.M then
      ∑ z ∈ l.shells X, l.weight X z * ((-1:ℂ)^a.2.1.card *
        p.value a.2.2 (select a.1 a.2.1 X z.1))
    else 0

def expand {W : ℤ} : Plan ℂ m W → Expansion m
  | .stop w => ⟨Vec m,terminalPoints (Fin m) ((m:ℤ)*w^2),
      fun Y X => if (∑ i, (X i-Y i)^2) ≤ 0 then 1 else 0⟩
  | .step l t => step l (expand t)

theorem size (p : Plan ℂ m W) : (expand p).indices.card = paths p := by
  induction p with
  | stop => rfl
  | step l t ih =>
    simp only [expand,step,card_sigma,card_product,ih,paths,masks]

theorem exact (p : Plan ℂ m W) (X : Vec m) : (expand p).sumAt X = run p X := by
  induction p generalizing X with
  | stop => rfl
  | step l t ih =>
    rw [expand,run]
    simp only [sumAt,step,sum_sigma,sum_product,masks]
    simp_rw [sum_ite_irrel,sum_const_zero]
    conv_rhs =>
      simp only [mul_sum]
      rw [sum_comm]
      rw [sum_filter]
    refine sum_congr rfl fun I _ => ?_
    split
    · rw [sum_comm (s := l.shells X)]
      refine sum_congr rfl fun J _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum,← mul_sum]
      exact congrArg (fun a => l.weight X z * ((-1:ℂ)^J.card * a)) (ih _)
    · rfl

def intervals (p : Expansion m) (a b : Vec m) : Expansion m where
  ι := Mask m × p.ι
  indices := masks m ×ˢ p.indices
  value u X := (-1:ℂ)^u.1.card * p.value u.2
    (select univ u.1 (fun i => X i-a i) (fun i => X i-b i))

theorem interval_exact {B : ℤ} (p : Plan ℂ m (2*B)) (a b X : Vec m) :
    ((expand p).intervals a b).sumAt X = box p a b X := by
  simp only [sumAt,intervals,sum_product,← mul_sum,box,masks]
  exact sum_congr rfl fun J _ => congrArg ((-1:ℂ)^J.card * ·) (exact p _)

theorem interval_size (p : Plan ℂ m W) (a b : Vec m) :
    ((expand p).intervals a b).indices.card = 2^m * paths p := by
  simp [intervals,masks,size]

end Expansion
end ECSolve.ShortBox
