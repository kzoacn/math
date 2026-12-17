import ECSolve.PaperQuotientSplitFree
import ECSolve.PaperQuotientSplitRanges

namespace ECSolve.ShortBox.Lifted.Grid.Free
open Finset ECIdentity.Joint
variable {m g A V : ℕ} {d : Fin m → ℕ}

def flip (i : Fin m) (x : Vec m) : Vec m := fun j => if i = j then -x j else x j

def reflect (i : Fin m) (p : Point m g) : Point m g :=
  (fun j => (flip i (p.1 j).1,flip i (p.1 j).2),flip i p.2)

@[simp] theorem flip_sq (i j : Fin m) (x : Vec m) : (flip i x j)^2 = (x j)^2 := by
  unfold flip
  split <;> simp

@[simp] theorem flip_norm (i : Fin m) (u : Pair m) :
    normSq (flip i u.1,flip i u.2) = normSq u := by simp [normSq]

@[simp] theorem flip_invol (i : Fin m) (x : Vec m) : flip i (flip i x) = x := by
  funext j
  unfold flip
  split <;> simp

@[simp] theorem reflect_invol (i : Fin m) (p : Point m g) : reflect i (reflect i p) = p := by
  simp [reflect]

@[simp] theorem reflect_mem (i : Fin m) (p : Point m g) :
    reflect i p ∈ space A V g d ↔ p ∈ space A V g d := by
  simp [mem_space,reflect]

@[simp] theorem reflect_coeff (l : Level A m) (i : Fin m) (p : Point m g) :
    coeff l (reflect i p) = coeff l p := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [coeff,coeff,show tail (reflect i p) = reflect i (tail p) from rfl,ih]
    simp [index,reflect]

theorem reflect_out (i : Fin m) (p : Point m g) :
    output A d (reflect i p) = flip i (output A d p) := by
  induction g generalizing d with
  | zero => rfl
  | succ g ih =>
    rw [output,output,show tail (reflect i p) = reflect i (tail p) from rfl,ih]
    funext j
    simp only [reflect,join,flip]
    split_ifs <;> ring

end ECSolve.ShortBox.Lifted.Grid.Free

namespace ECSolve.FineDigits.Signed.Parity
open ECIdentity.Joint Finset
variable {σ : Type*} [Fintype σ] (c : σ → ℤ) (x : σ → ℤ)

def value (v : ℤ) := v + ∑ j, c j * x j
def low (r : ℤ) := 1 + 2*r - ∑ j, (c j % 2) * x j
def half (r : ℤ) := 1 + r + ∑ j, (c j / 2) * x j

theorem identity (r : ℤ) : value c x (low c x r) = 2 * half c x r - 1 := by
  unfold value low half
  have he : ∑ j, c j * x j = ∑ j, ((c j%2)*x j + 2*((c j/2)*x j)) := by
    refine sum_congr rfl fun j _ => ?_
    conv_lhs => lhs; rw [← Int.emod_add_mul_ediv (c j) 2]
    ring
  rw [he,sum_add_distrib,← mul_sum]
  ring

theorem bijection (v : ℤ) : Odd (value c x v) ↔ ∃! r, low c x r = v := by
  constructor
  · rintro ⟨a,he⟩
    let r := a - ∑ j, (c j / 2)*x j
    have hh := identity c x r
    have hl : half c x r = 1+a := by unfold half r; ring
    rw [hl] at hh
    unfold value at hh he
    have hv : low c x r = v := by omega
    refine ⟨r,hv,fun s hs => ?_⟩
    unfold low at hv hs
    omega
  · rintro ⟨r,rfl,_⟩
    rw [identity]
    exact ⟨half c x r - 1,by ring⟩

theorem radius (r D : ℤ) (hv : |low c x r| ≤ D) (hx : ∀ j, |x j| ≤ D) :
    2*|r| ≤ (Fintype.card σ + 1:ℤ)*D+1 := by
  have he : |∑ j, (c j%2)*x j| ≤ (Fintype.card σ : ℤ)*D := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s := univ) fun j _ =>
      show |(c j%2)*x j| ≤ D from by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le]; omega)).trans (hx j))
  unfold low at hv
  rw [add_mul,one_mul]
  rw [abs_le] at hv he
  rw [← abs_of_nonneg (by decide : (0:ℤ) ≤ 2),← abs_mul,abs_le]
  omega

variable {Y ι : Type*} {L : Y → ι → ℤ} {u : Y → σ → ℤ} {r : Y → ℤ}

theorem affine (hu : ∀ j, Poly L 1 (fun y => u y j)) (hr : Poly L 1 r) :
    Poly L 1 (fun y => low c (u y) (r y)) ∧ Poly L 1 (fun y => half c (u y) (r y)) :=
  ⟨((Poly.const 1).add (hr.const_mul 2)).sub
    (Poly.sum (p := fun j y => c j % 2 * u y j) fun j => (hu j).const_mul _),
   ((Poly.const 1).add hr).add
    (Poly.sum (p := fun j y => c j / 2 * u y j) fun j => (hu j).const_mul _)⟩

end ECSolve.FineDigits.Signed.Parity
