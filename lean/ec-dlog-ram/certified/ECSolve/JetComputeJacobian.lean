import ECSolve.JetCompute
import ECSolve.JetJacobian

/-!
# Uniform evaluation of the scalar corrections

The three indices of a row and the nine matrix positions are fixed
program indices. The seed and right-hand side vary with the input.
-/

namespace ECSolve.Jet.Scalar

open TraceCRT.BinaryPT Chart

variable {I : Type} {X : I → Tree} {L : I → Type} [∀ i, Pack (L i)] [∀ i, Field (L i)]
    {x : ∀ i, L i} {d : ∀ i, Triple (L i)}

theorem compute_variation (hL : PField X L) (hx : P X x)
    (hd : ∀ i, P X (fun t => d t i)) (j : ℕ) :
    P X (fun t => (variation (x t) j (d t)).val) := by
  have hv := hL.pow hx (P.const X (choose j))
  have hu := hL.pow hx (P.const X j)
  have hs := hL.sub hL.one hx
  have hb := hL.div (hL.mul hv (hL.sub hL.one hu)) (hL.pow hs (P.const X (j^2:ℕ)))
  have hp := hL.mul
    (hL.add (hL.mul (hL.mul (hL.natCast (P.const X (j^2-1))) (hd 1)) hv)
      (hL.mul (hL.mul (hL.natCast (P.const X (choose j)))
        (hL.pow hx (P.const X (choose j-1)))) (hd 0))) (hL.sub hL.one hu)
  have hq := hL.mul hv
    (hL.add (hL.neg (hL.mul (hL.mul (hL.natCast (P.const X j))
      (hL.pow hx (P.const X (j-1)))) (hd 0)))
      (hL.mul (hL.sub (hL.pow hu (P.const X 2)) (hL.inv hu)) (hd 2)))
  have hr := hL.mul hb (hL.mul
    (hL.mul (hL.natCast (P.const X (j^2:ℕ))) (hL.pow hs (P.const X (j^2-1))))
    (hL.add (hL.neg (hd 0)) (hL.mul
      (hL.sub (hL.pow hx (P.const X 2)) (hL.inv hx)) (hd 2))))
  exact (hL.sub (hL.add hp hq) hr).congr fun _ => (val_variation _ _ _).symm

theorem compute_entry (hL : PField X L) (hx : P X x) (i j : Fin 3) :
    P X (fun t => (entry (x t) i j).val) := by
  simp only [entry]
  refine compute_variation (d := fun t k => if k = j then (1:L t) else 0) hL hx ?_ (i.val+2)
  intro k
  by_cases h : k = j
  · simp only [if_pos h]
    exact hL.one
  · simp only [if_neg h]
    exact hL.zero

theorem compute_replace (hL : PField X L) (hx : P X x)
    (hd : ∀ i, P X (fun t => d t i)) (k i j : Fin 3) :
    P X (fun t => (replace (x t) (d t) k i j).val) := by
  by_cases h : j = k
  · simp only [replace,if_pos h,val_lit]
    exact hd i
  · simp only [replace,if_neg h]
    exact compute_entry hL hx i j

theorem compute_det (hL : PField X L) {M : ∀ i, Fin 3 → Fin 3 → Scalar (L i)}
    (h : ∀ a b, P X (fun t => (M t a b).val)) :
    P X (fun t => (determinant (M t)).val) := by
  have hp (a b c) := hL.mul (hL.mul (h 0 a) (h 1 b)) (h 2 c)
  exact hL.sub (hL.add (hL.add (hL.sub (hL.sub (hp 0 1 2) (hp 0 2 1))
    (hp 1 0 2)) (hp 1 2 0)) (hp 2 0 1)) (hp 2 1 0)

theorem compute_solve (hL : PField X L) (hx : P X x)
    (hd : ∀ i, P X (fun t => d t i)) (k : Fin 3) :
    P X (fun t => (solve (x t) (d t) k).val) :=
  hL.div (compute_det hL (M := fun t => replace (x t) (d t) k)
    (compute_replace hL hx hd k))
    (compute_det hL (M := fun t => entry (x t)) (compute_entry hL hx))

end ECSolve.Jet.Scalar
