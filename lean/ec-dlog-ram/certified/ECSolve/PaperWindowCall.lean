import ECSolve.PaperWindowForms

namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Real
variable {l m h N k : ℕ}

def join (S : Squares l N) (T : Squares l k) : Squares l (N+k) :=
  ⟨Fin.append S.weight T.weight,Fin.append S.form T.form⟩

theorem join_nonneg {S : Squares l N} {T : Squares l k}
    (hs : ∀ i, 0 ≤ S.weight i) (ht : ∀ i, 0 ≤ T.weight i) (i : Fin (N+k)) :
    0 ≤ (join S T).weight i := by
  cases i using Fin.addCases <;> simp only [join,Fin.append_left,Fin.append_right]
  · apply hs
  · apply ht

theorem join_energy (S : Squares l N) (T : Squares l k) (v : BinaryEC.Duplication.Vec l) :
    (join S T).energy v = S.energy v + T.energy v := by
  rw [Squares.energy,Fin.sum_univ_add]
  simp only [join,Fin.append_left,Fin.append_right,Squares.energy]

variable (a : Fin h → Damping.Axis) (R : Fin h → Row l m)
    (S : Squares l N) (Q : Quad l)

def call (s p : ℕ) (i : Damping.Frequency a) :=
  (join S (rowSquares a R s)).evaluate (Q.add (rowPhase a R i)) p

theorem call_error {Z : Type} (J : Z → Fin h → ℕ) (u : Z → ℂ) (s p : ℕ)
    (hs : 1 ≤ s) (hm : Summable (Damping.mass a π J u))
    (E : Lattice l ≃ Z) (hw : ∀ j, 0 ≤ S.weight j)
    (hu : ∀ x, u (E x) = factor (S.energy (embed x)) (Q.eval (embed x)))
    (hr : ∀ x j, normRow (embed x) (R j) = J (E x) j) (i : Damping.Frequency a) :
    ‖toC (call a R S Q s p i) - Damping.response a (π*s) J u i‖ ≤ 1/(2:ℝ)^p := by
  apply gaussian_response a i J u s p hs hm E _ _ (join_nonneg hw (row_nonneg a R s))
  intro x
  rw [integrand_factor a i J u s (E x) _ _ (hu x),join_energy,Quad.eval_add,
    energy_eq a R _ _ (hr x),row_phase_eq a R _ _ (hr x)]

variable {Z : Type} {d n : ℕ} (u : Z → ℂ) (X Y : Z → Fin d → ℝ)
    (ε D : ℚ) (M : ℕ) (b : Fin d → Bool) (F : Modes d l)
    (E : Lattice l ≃ Variables (d+d) n × Z)

theorem atom_factor
    (hu : ∀ x, u (E x).2 = factor (S.energy (embed x)) (Q.eval (embed x)))
    (hx : ∀ x i, (F.X i).eval (embed x) = X (E x).2 i)
    (hy : ∀ x i, (F.Y i).eval (embed x) = Y (E x).2 i)
    (hj : ∀ x i, (F.j i).eval (embed x) = (E x).1.1 (Fin.castAdd d i))
    (hk : ∀ x i, (F.k i).eval (embed x) = (E x).1.1 (Fin.natAdd d i)) (x : Lattice l) :
    atom u X Y ε D M b (E x) =
      factor ((join S (F.squares ε D)).energy (embed x))
        ((Q.add (F.phase D M b)).eval (embed x)) := by
  rw [join_energy,Quad.eval_add,factor_add,F.result ε D M b _ _ _ (hj x) (hk x)]
  simp only [atom,hu,hx,hy]

open ECIdentity.ShortWindow Damping

def shiftRow (a c : Vec m) (I : Finset (Fin m)) (x : Row l m) : Row l m :=
  fun i => (x i).add (Aff.const (-(if i ∈ Finset.univ \ I then a i else c i : ℤ)))

variable (e w : ℕ) (a c : Vec (d+d))
  (i : ((Expansion.expand (build ℂ (d+d) n e)).intervals a c).ι)
  (x : Row l (d+d)) (z : Path l (d+d) n)

def treeCall (t : Tree (d+d) n) (I : Finset (Fin (d+d))) (p r : ℕ) :=
  let R := fullRows t e x (shiftRow a c I x) z
  signedApprox t e w p r I.card
    (call (axes t e w) R (join S (F.squares ε D)) (Q.add (F.phase D M b))
      (precision (count n+1) p (bits t e w+r) (coeffBits t e w))
      (aggregateBits (axes t e w) p (bits t e w+r) (coeffBits t e w)))

noncomputable def branchCall (p r : ℕ) :=
  treeCall S Q ε D M b F e w a c x z (compile n e i.2) i.1 p r

theorem branchCall_error (p r : ℕ)
    (he : 0 ≤ ε) (hs : Summable fun j => ‖u j‖) (hr : ∑' j, ‖u j‖ ≤ 2^r)
    (hw : ∀ j, 0 ≤ S.weight j)
    (hu : ∀ v, u (E v).2 = factor (S.energy (embed v)) (Q.eval (embed v)))
    (hx : ∀ v j, (F.X j).eval (embed v) = X (E v).2 j)
    (hy : ∀ v j, (F.Y j).eval (embed v) = Y (E v).2 j)
    (hj : ∀ v j, (F.j j).eval (embed v) = (E v).1.1 (Fin.castAdd d j))
    (hk : ∀ v j, (F.k j).eval (embed v) = (E v).1.1 (Fin.natAdd d j))
    (hv : ∀ v j, (x j).eval (embed v) = (E v).1.1 j)
    (ha : ∀ v j k, ((z j).1 k).eval (embed v) = ((E v).1.2 j).1 k)
    (hb : ∀ v j k, ((z j).2 k).eval (embed v) = ((E v).1.2 j).2 k) :
    ‖toC (branchCall S Q ε D M b F e w a c i x z p r) -
      Endpoint.contribution ((Expansion.expand (build ℂ (d+d) n e)).intervals a c)
        (Endpoint.kernel u X Y ε D M b) w i‖ ≤ 1/(2:ℝ)^p := by
  have he' : 0 ≤ (ε:ℝ) := by exact_mod_cast he
  apply signed_error e w u X Y ε D M b a c i he' hs p r hr
  intro j
  have hm := (atom_mass u X Y ε D M b (compile n e i.2) e w (start a c i.1) he' hs r hr).1
  apply call_error _ _ _ _ _ _ _ _ _ hm E (join_nonneg hw (F.nonneg ε D he))
    (atom_factor S Q u X Y ε D M b F E hu hx hy hj hk)
  · intro v
    apply fullRows_eq _ _ _ _ _ _ _ _ (hv v) _ (ha v) (hb v)
    intro k
    simp only [shiftRow,Aff.eval_add,Aff.eval_const,hv,start,select]
    split <;> simp [sub_eq_add_neg]
  · unfold precision
    omega

end ECSolve.ShortBox.Window
