import ECSolve.PaperSphereCRTRun


namespace ECSolve.FineDigits.SphereCRT
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Signed Signed.Compress
open scoped Classical
attribute [local instance] Pullback.colOrder
variable {A g m Y d a d₀ : ℕ}
    (B : Presentation) (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (R lo hi J : ℕ)

open SphereOuter
variable (v : Pullback.Forms (Sphere.alphabet R a) a) (hb : 2 < Sphere.alphabet R a)
    (s : ℕ) (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a)
    (M D : ℕ) (y : (RingAt B (Free.mass l (2*g) (levels L r)))ˣ)
    (bases : Coset m (2*g) → ∀ ℓ, ZMod ℓ → SlotsFor a m g → ZMod ℓ)


noncomputable def nodePoly := Teich.interpolate (auxDegree B (Sphere.alphabet R a) a A m D g)
    (Scalar.primes (auxDegree B (Sphere.alphabet R a) a A m D g)
      (Nat.clog 2 (size B w j r L l R a D)))
    (sample w j r L l R lo hi J M D bases)

def node := compute (auxDegree B (Sphere.alphabet R a) a A m D g)
    (Nat.clog 2 (size B w j r L l R a D))
    (sample w j r L l R lo hi J M D bases)

theorem node_eq (hA : 0 < A) (hJ : J ≤ Sphere.radius R a)
    (he : ∀ (c : Coset m (2*g)) (ℓ : ℕ) (x : ZMod ℓ), bases c ℓ x = localBases B w j v r L l hb s V C M y c (ℓ:=ℓ) x)
    (i : ℕ) :
    node B w j r L l R lo hi J M D bases i =
      (nodePoly B w j r L l R lo hi J M D bases).coeff i := by
  obtain ⟨hd,hw⟩ := aux_bound B w j v r L l hb s V C (Sphere.shell R a lo hi J) M D y
  exact compute_eq _ _ _ _ hd
    ((hw.trans (size_bound B w j r L l R lo hi J a D)).trans (Nat.le_pow_clog (by decide) _))
    (fun ℓ h x => (sample_eq B w j r L l R lo hi J v hb s V C M D y bases hA hJ he ℓ
      (Scalar.primes_spec h).1 x).trans (local_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ℓ x)) i


theorem node_bound :
    (nodePoly B w j r L l R lo hi J M D bases).natDegree ≤
      auxDegree B (Sphere.alphabet R a) a A m D g := by
  unfold nodePoly Teich.interpolate
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  apply Polynomial.natDegree_C_mul_le _ _ |>.trans
  rw [Polynomial.natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

end ECSolve.FineDigits.SphereCRT
