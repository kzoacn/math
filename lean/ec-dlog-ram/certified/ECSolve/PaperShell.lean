import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The finite linear algebra step of Lemma 5.1. -/
namespace ECSolve.Shell
open Finset
variable {K Z J : Type} [Field K] [Fintype Z] [Fintype J]

theorem common (a : Z → J → K)
    (relations : ∀ b : Z → K, (∀ j, ∑ z, a z j * b z = 0) → ∑ z, b z = 0) :
    ∃ c : J → K, ∀ z, ∑ j, c j * a z j = 1 := by
  classical
  let f := (Matrix.of fun j z => a z j).mulVecLin
  let g : Module.Dual K (Z → K) := ∑ z, LinearMap.proj z
  have hg (b) : g b = ∑ z, b z := by simp [g]
  have h : g ∈ f.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro b hb
    rw [hg]
    exact relations b fun j => congrFun (LinearMap.mem_ker.mp hb) j
  obtain ⟨φ,hφ⟩ := h
  refine ⟨fun j => φ (Pi.single j 1), fun z => ?_⟩
  have e := DFunLike.congr_fun hφ (Pi.single z 1)
  rw [LinearMap.dualMap_apply, hg] at e
  have hf : f (Pi.single z 1) = a z := by
    ext j
    change ∑ i, a i j * ((Pi.single z (1:K) : Z → K) i) = a z j
    simp [Pi.single_apply]
  rw [hf] at e
  have he : φ (a z) = 1 := by simpa [Pi.single_apply] using e
  calc
    _ = φ (∑ j, a z j • (Pi.single j (1:K) : J → K)) := by
      simp [map_sum, mul_comm]
    _ = 1 := by
      convert he using 2
      ext j
      simp [Pi.single_apply]

/-- Transfer common weights to the actual finite shell lists used by a layer.
The lists can vary across inputs with the same residue. -/
theorem partition {X T : Type} [DecidableEq J] (a : Z → J → K)
    (relations : ∀ b : Z → K, (∀ j, ∑ z, a z j * b z = 0) → ∑ z, b z = 0)
    (label : X → Z) (shells : X → Finset T) (index : X → T → J)
    (counts : ∀ x j, ((#{t ∈ shells x | index x t = j} : ℕ) : K) = a (label x) j) :
    ∃ c : J → K, ∀ x, ∑ t ∈ shells x, c (index x t) = 1 := by
  obtain ⟨c,hc⟩ := common a relations
  refine ⟨c, fun x => ?_⟩
  rw [← sum_fiberwise_of_maps_to' (g := index x) (s := shells x)
    (fun _ _ => mem_univ _) c, ← hc (label x)]
  exact sum_congr rfl fun j _ => by rw [sum_const, nsmul_eq_mul, counts, mul_comm]

end ECSolve.Shell
