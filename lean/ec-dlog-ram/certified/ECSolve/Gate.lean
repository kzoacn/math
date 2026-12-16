import ECSolve.Period

/-!
# A support theorem over the target field

We prove both directions directly over the field. In particular the case of
a true relation uses no lift to an integral domain without relations.
-/

noncomputable section
namespace ECSolve.Frame

open ECIdentity.Division ECIdentity.Telescope Finset

variable {A K : Type*} [AddCommGroup A] [Field K] (F : Frame A K)

theorem relation_edge {v : A} (hv : F.W v = 0) (hm : F.W (v-F.e) ≠ 0)
    (hp : ∀ k : ℕ, F.W (k • v + F.e) ≠ 0)
    (hq : ∀ k : ℕ, F.W (k • v + (F.e+F.e)) ≠ 0)
    {i j : ℕ} (hij : i ≤ j) (ho : Odd (j-i)) :
    F.C (j-i) v * F.W (j • v+i • v+(F.e+F.e)) * F.W (v+F.e)^2 =
    ((j-i : ℕ) : K) * F.W (v+(F.e+F.e)) * F.W (i • v+F.e)^2 * F.W (j • v+F.e)^2 := by
  have ho' : Odd (j+i) := by
    obtain ⟨d,hd⟩ := ho
    exact ⟨d+i, by omega⟩
  obtain ⟨k,hk⟩ := ho'
  have ht := edges_degree hij ho hk
  rw [F.C_zero hv ho, ← add_nsmul, hk,F.odd_values hv hm hq,
    F.period_squares hv hp i,F.period_squares hv hp j]
  have he : (F.W (v+F.e)^2)^(2*k) * F.W (v+F.e)^2 =
      (F.W (v+F.e)^i)^2 * (F.W (v+F.e)^j)^2 := by
    rw [← pow_succ, ← hk,pow_add]
    ring
  have hx : F.X v^formalDegree (j-i) * F.X v^(2*k^2) =
      (F.X v^tri i)^2 * (F.X v^tri j)^2 := by
    rw [← pow_add,ht,pow_add]
    ring
  calc
    _ = ((j-i : ℕ) : K) * F.W (v+(F.e+F.e)) *
        ((F.W (v+F.e)^2)^(2*k) * F.W (v+F.e)^2) *
        (F.X v^formalDegree (j-i) * F.X v^(2*k^2)) := by ring
    _ = _ := by rw [he,hx]; ring

def mass (a : ℕ → ℕ) (n : ℕ) (v : A) :=
  weighted F.W F.e v a (fun b => F.C b v) n

theorem relation_mass {v : A} (hv : F.W v = 0) (hm : F.W (v-F.e) ≠ 0)
    (hp : ∀ k : ℕ, F.W (k • v + F.e) ≠ 0)
    (hq : ∀ k : ℕ, F.W (k • v + (F.e+F.e)) ≠ 0)
    {a : ℕ → ℕ} {n : ℕ} (h0 : a 0 = 0) (hmono : ∀ i < n, a i ≤ a (i+1))
    (ho : ∀ i < n, Odd (a (i+1)-a i)) :
    F.mass a n v * F.W (v+F.e)^2 =
      (a n : K) * F.W (v+(F.e+F.e)) * ∏ i ∈ range (n+1), F.W (a i • v + F.e)^2 := by
  let p : ℕ → K := fun i => F.W (a i • v + F.e)^2
  have ht : (a n : K) = ∑ i ∈ range n, ((a (i+1)-a i : ℕ) : K) := by
    calc
      _ = ∑ i ∈ range n, ((a (i+1) : K) - (a i : K)) := by
        rw [sum_range_sub (fun i => (a i : K)) n, h0, Nat.cast_zero, sub_zero]
      _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.cast_sub (hmono _ (mem_range.mp hi))]
  rw [mass, weighted, sum_mul, ht,sum_mul,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have hc : p i * p (i+1) * (∏ j ∈ rest n i, p j) = ∏ j ∈ range (n+1), p j := by
    have hl : i+1 ∈ (range (n+1)).erase i := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    rw [rest,mul_assoc,mul_prod_erase _ _ hl,mul_prod_erase _ _ (mem_range.mpr (by omega))]
  change _ = _ * (∏ j ∈ range (n+1), p j)
  rw [← hc]
  unfold p
  linear_combination (∏ j ∈ rest n i, F.W (a j • v + F.e)^2) *
    F.relation_edge hv hm hp hq (hmono i h) (ho i h)

variable [DecidableEq K] (reg : F.Regular) (sp : F.Spans) (long : Long F.base)

include reg sp long in
theorem avoid {v : A} (hv : F.W v = 0) {u : A} (hu : F.W u ≠ 0)
    (k : ℕ) : F.W (k • v+u) ≠ 0 := by
  rw [Ne,F.kernel reg sp long, map_add,map_nsmul,(F.kernel reg sp long v).mp hv,
    smul_zero,zero_add,← F.kernel reg sp long]
  exact hu

include reg sp long in
theorem nonzero_mass {v : A} (hv : F.W v = 0)
    {a : ℕ → ℕ} {n : ℕ} (h0 : a 0 = 0) (hmono : ∀ i < n, a i ≤ a (i+1))
    (ho : ∀ i < n, Odd (a (i+1)-a i)) (hchar : (a n : K) ≠ 0) :
    F.mass a n v ≠ 0 := by
  have hm := (F.neighbors v (F.all_active reg sp v) hv).2
  have hp := F.avoid reg sp long hv (show F.W F.e ≠ 0 by rw [F.one]; exact one_ne_zero)
  have hq := F.avoid reg sp long hv (show F.W (F.e+F.e) ≠ 0 by rw [F.two]; exact F.ha)
  have hq' := hq 1
  rw [one_nsmul] at hq'
  exact left_ne_zero_of_mul (ne_of_eq_of_ne (F.relation_mass hv hm hp hq h0 hmono ho)
    (mul_ne_zero (mul_ne_zero hchar hq')
      (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp (a i)))))

include reg sp long in
theorem vanishing_mass {v : A} (hv : F.W v ≠ 0)
    {a : ℕ → ℕ} {n : ℕ} (h0 : a 0 = 0) (hmono : ∀ i < n, a i ≤ a (i+1))
    (ho : ∀ i < n, Odd (a (i+1)-a i)) (hend : Odd (a n))
    (hkill : F.W (a n • v) = 0) :
    F.mass a n v = 0 := by
  let R : ℕ → K := fun b => F.W (b • v) / F.W v
  have hr : ∀ b : ℕ, F.W (b • v) = F.W v * R b := fun b => (mul_div_cancel₀ _ hv).symm
  have hh : F.mass a n v = weighted F.W F.e v a R n := by
    unfold mass weighted
    refine sum_congr rfl fun i hi => ?_
    have hd := F.no_double_zero reg sp long hend hkill
    have eq := mul_left_cancel₀ hv ((F.mul_odd reg sp long hd (ho i (mem_range.mp hi))).symm.trans
      (hr _))
    simp only [eq]
  rw [hh, regular_identity F.netLaw hv h0 n hmono hr]
  simp [R, hkill]

/-- Pointwise support, without a generic comparison, any order factorization,
or any hypothesis excluding zero intermediate factors in the product. -/
theorem support {a : ℕ → ℕ} {n : ℕ} (h0 : a 0 = 0) (hmono : ∀ i < n, a i ≤ a (i+1))
    (ho : ∀ i < n, Odd (a (i+1)-a i)) (hend : Odd (a n)) (hchar : (a n : K) ≠ 0)
    (v : A) (hkill : a n • F.hom reg sp long v = 0) :
    F.mass a n v ≠ 0 ↔ F.hom reg sp long v = 0 := by
  rw [← map_nsmul, ← F.kernel reg sp long] at hkill
  rw [← F.kernel reg sp long]
  constructor
  · exact fun h => by_contra fun hv => h (F.vanishing_mass reg sp long hv h0 hmono ho hend hkill)
  exact fun hv => F.nonzero_mass reg sp long hv h0 hmono ho hchar

end ECSolve.Frame
