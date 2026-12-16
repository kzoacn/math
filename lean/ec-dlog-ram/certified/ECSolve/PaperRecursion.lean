import ECIdentity.ShortWindow

/-! Iteration of the short-window identity with certified shell data. -/
namespace ECSolve.ShortBox
open Finset ECIdentity.ShortWindow

abbrev Vec (m : ℕ) := Fin m → ℤ
variable {m : ℕ} {R : Type} [CommRing R] {W : ℤ}

structure Layer (R : Type) [CommRing R] (m : ℕ) (W : ℤ) where
  A : ℤ
  M : ℤ
  U : ℤ
  next : ℤ
  pos : 1 ≤ U
  scale : W^2 ≤ U^5
  lower : U ≤ A^2+1
  upper : A^2+1 ≤ 10*U
  budget : 3*M ≤ 4*(m:ℤ)*(A^2+1)^2
  radius : 40^2*U^3 ≤ next^2
  shells : Vec m → Finset (Vec m × Vec m)
  weight : Vec m → Vec m × Vec m → R
  unit_sum : ∀ X, ∑ z ∈ shells X, weight X z = 1
  energy : ∀ X, ∀ z ∈ shells X,
    (∑ i, ((X i - (A^2+1)*z.1 i - A*z.2 i)^2 + (z.2 i)^2)) ≤ M

inductive Plan (R : Type) [CommRing R] (m : ℕ) : ℤ → Type
  | stop (W : ℤ) : Plan R m W
  | step {W : ℤ} (l : Layer R m W) (tail : Plan R m l.next) : Plan R m W

def run {W : ℤ} : Plan R m W → Vec m → R
  | .stop w, X =>
    ∑ Y ∈ terminalPoints (Fin m) ((m:ℤ)*w^2),
      if (∑ i, (X i-Y i)^2) ≤ 0 then (1:R) else 0
  | .step l tail, X =>
    ∑ z ∈ l.shells X, l.weight X z *
      ∑ I ∈ (univ : Finset (Fin m)).powerset with (∑ i ∈ I, (X i)^2) ≤ (l.A^2+1)*l.M,
        ∑ J ∈ I.powerset, (-1:R)^J.card * run tail (select I J X z.1)

theorem run_correct (p : Plan R m W) (X : Vec m) (hw : (∑ i, (X i)^2) ≤ (m:ℤ)*W^2) :
    run p X = ∏ i, H R (X i) := by
  induction p generalizing X with
  | stop w => exact (terminal_value R hw).symm
  | @step w l tail ih =>
    conv_rhs => rw [← one_mul (∏ i, H R (X i)), ← l.unit_sum X, sum_mul]
    rw [run]
    refine sum_congr rfl fun z hz => congrArg (l.weight X z * ·) ?_
    let r := fun i => X i - (l.A^2+1)*z.1 i - l.A*z.2 i
    let Δ := fun i => r i + l.A*z.2 i
    have hd : ∀ i ∈ univ, Δ i = r i + l.A*z.2 i := fun _ _ => rfl
    have hx : ∀ i ∈ univ, X i = (l.A^2+1)*z.1 i + Δ i := by
      intro i _
      dsimp [Δ,r]
      ring
    rw [(recursive_window R rfl hd (l.energy X z hz) hx hw).1]
    refine sum_congr rfl fun I hi => sum_congr rfl fun J _ => congrArg ((-1:R)^J.card * ·) ?_
    obtain ⟨hs,hb⟩ := mem_filter.mp hi
    have hcard : (univ : Finset (Fin m)).card = m := by simp
    have h := branch_radius J rfl (mem_powerset.mp hs) hd (l.energy X z hz) hx (W := w) (by simpa using hw) hb
      l.pos l.scale l.lower l.upper (by simpa using l.budget) l.radius
    rw [hcard] at h
    rw [ih _ h, half_line_value]

def box {B : ℤ} (p : Plan R m (2*B)) (a b X : Vec m) : R :=
  ∑ J ∈ (univ : Finset (Fin m)).powerset, (-1:R)^J.card *
    run p (select univ J (fun i => X i-a i) (fun i => X i-b i))

theorem box_correct {B : ℤ} (p : Plan R m (2*B)) (a b X : Vec m)
    (hab : ∀ i, a i ≤ b i) (ha : ∀ i, |a i| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (hx : (∑ i, (X i)^2) ≤ (m:ℤ)*B^2) :
    box p a b X = ∏ i, if a i ≤ X i ∧ X i < b i then (1:R) else 0 := by
  rw [box, interval_product R univ a b X (fun i _ => hab i)]
  refine sum_congr rfl fun J _ => congrArg ((-1:R)^J.card * ·) (run_correct _ _ ?_)
  have he : ∀ i ∈ univ, |select univ J a b i| ≤ B := by
    intro i _
    unfold select
    split
    · exact ha i
    · exact hb i
  have h := initial_radius (X := X) (by simpa using hx) he
  have eq : select univ J (fun i => X i-a i) (fun i => X i-b i) =
      fun i => X i - select univ J a b i := by
    funext i
    unfold select
    split <;> rfl
  rw [eq]
  simpa using h

end ECSolve.ShortBox
