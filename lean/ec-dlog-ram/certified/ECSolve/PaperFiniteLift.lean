import ECSolve.PaperThetaLaw

/-! Integer lifting alternative to the positive-characteristic part of §5.1.

For the two-square norm use cleared rational shell weights. Each level
contributes the same positive integer D to every residue. Lift a node
summand once per represented output before inserting shell factors.
The sum over representations in ℤ[X] is then a known integer multiple of
the desired lift. Divide coefficients after exact reconstruction, before
any reduction to the input field. This even works when p divides D. -/

namespace ECSolve.ShortBox.Lifted
open ECSolve.ShortBox.Theta Finset Polynomial

structure Level (A m : ℕ) where
  D : ℕ
  pos : 0 < D
  weight : Fin (cutoff A m+1) → ℤ
  identity : ∀ z : Label A m,
    ∑ j, weight j * ((slice z j).card:ℤ) = D

theorem level_exists (A n : ℕ) : Nonempty (Level A (n+1)) := by
  obtain ⟨c,hc⟩ := common_weights A n
  obtain ⟨D,hD,w,hw⟩ := clear_denominators c hc
  exact ⟨⟨D,hD,w,hw⟩⟩

variable {A m : ℕ}

theorem Level.mass (l : Level A m) (z : Label A m) :
    ∑ u ∈ fiber A (cutoff A m) z, l.weight (index (cutoff A m) u) = l.D := by
  rw [← sum_fiberwise_of_maps_to' (g := index (cutoff A m))
    (s := fiber A (cutoff A m) z) (fun _ _ => mem_univ _) l.weight, ← l.identity z]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  have e := truncate A (cutoff A m) z j
  unfold counts coeff at e
  unfold counts at e
  have eq := Nat.cast_injective (R := ℚ) e
  exact congrArg (fun n : ℕ => l.weight j * (n:ℤ)) eq

/-- The state may store any tuple of active coordinates. Inactive coordinates
can be dropped or copied between levels. -/
inductive Plan (A : ℕ) (X : Type)
  | done
  | step {m : ℕ} (l : Level A m) (target : X → Vec m)
      (next : X → Vec m → X) (tail : Plan A X)

variable {X : Type}

def quotient (A : ℕ) (y : Vec m) (u : Pair m) : Vec m :=
  fun i => (y i - (u.1 i + (A:ℤ)*u.2 i)) / ((A:ℤ)^2+1)

theorem digit (y : Vec m) (u : Pair m)
    (hu : u ∈ fiber A (cutoff A m) (label A y)) (i : Fin m) :
    y i = u.1 i + (A:ℤ)*u.2 i + ((A:ℤ)^2+1)*quotient A y u i := by
  have he := congrFun (congrArg Prod.fst (recover A y u (mem_filter.mp hu).2)) i
  change y i - ((A:ℤ)^2+1)*quotient A y u i - (A:ℤ)*u.2 i = u.1 i at he
  linarith

def factor : Plan A X → ℕ
  | .done => 1
  | .step l _ _ t => l.D * factor t

theorem factor_pos (p : Plan A X) : 0 < factor p := by
  induction p with
  | done => exact Nat.one_pos
  | step l _ _ _ ih => exact Nat.mul_pos l.pos ih

noncomputable def expand : Plan A X → X → ℤ[X] → ℤ[X]
  | .done, _, v => v
  | @Plan.step _ _ n l y next t, x, v =>
    ∑ u ∈ fiber A (cutoff A n) (label A (y x)),
      C (l.weight (index _ u)) * expand t (next x (quotient A (y x) u)) v

theorem expand_eq (p : Plan A X) (x : X) (v : ℤ[X]) :
    expand p x v = C (factor p : ℤ)*v := by
  induction p generalizing x with
  | done => simp [expand,factor]
  | @step m l y next t ih =>
    simp only [expand,ih,← sum_mul,← map_sum,l.mass,factor,Nat.cast_mul,map_mul,mul_assoc]

noncomputable def reconstruct (D : ℕ) (v : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range (v.natDegree+1), C (v.coeff i / (D:ℤ)) * Polynomial.X^i

theorem reconstruct_correct {D : ℕ} (hD : 0 < D) (v : ℤ[X]) :
    reconstruct D (C (D:ℤ)*v) = v := by
  have hn : (D:ℤ) ≠ 0 := by omega
  unfold reconstruct
  simp only [natDegree_C_mul hn,coeff_C_mul,Int.mul_ediv_cancel_left _ hn]
  exact v.as_sum_range_C_mul_X_pow.symm

theorem field_sum (K : Type) [Field K] (φ : ℤ[X] →+* K)
    (p : Plan A X) (s : Finset X) (v : X → ℤ[X]) :
    φ (reconstruct (factor p) (∑ x ∈ s, expand p x (v x))) = ∑ x ∈ s, φ (v x) := by
  simp_rw [expand_eq]
  rw [← mul_sum,reconstruct_correct (factor_pos p),map_sum]

end ECSolve.ShortBox.Lifted
