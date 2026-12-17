import ECSolve.GaussPeriod
import ECSolve.HKZInverse

/-!
# The rational Gram subroutine and the order of its columns

The analytic reduction only asks for some order making the Gram matrix
triangular in orthonormal coordinates. We keep the actual order of the
computed columns, so the integer enumeration can use the same table.
-/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix

abbrev Reducer := ∀ r : ℕ, Matrix (Fin r) (Fin r) ℚ → Matrix (Fin r) (Fin r) ℤ

def Reduces (R : Reducer) : Prop :=
  ∀ (r : ℕ) (G : Matrix (Fin r) (Fin r) ℚ),
    (G.map (fun x => (x:ℝ)))ᵀ = G.map (fun x => (x:ℝ)) →
    Definite (G.map (fun x => (x:ℝ))) →
      IsUnit (R r G).det ∧
        ∃ A : ℕ → ℕ → ℝ, HKZRows r A ∧ SizeReduced r A ∧
          congruence (G.map (fun x => (x:ℝ))) (R r G) =
            Enumeration.rows A r * (Enumeration.rows A r)ᵀ

variable {d : ℕ}

/-- The two integer directions are computed once and reused at every site. -/
structure Basis (d : ℕ) where
  U : ZMat d
  W : ZMat d

def Basis.Valid (S : Basis d) := IsUnit S.U.det ∧ S.W = S.U⁻¹

def reorder {α : Type*} (M : Matrix (Ax d) (Ax d) α) :=
  M.submatrix (order d) (order d)

def restore {α : Type*}
    (M : Matrix (Fin (Fintype.card (Ax d))) (Fin (Fintype.card (Ax d))) α) :=
  M.submatrix (order d).symm (order d).symm

theorem reorder_restore {α : Type*}
    (M : Matrix (Fin (Fintype.card (Ax d))) (Fin (Fintype.card (Ax d))) α) :
    reorder (restore M) = M := by
  ext i j
  simp [reorder,restore]

def makeBasis (R : Reducer) (T : Table d) : Basis d :=
  let M := R _ (reorder (Table.imag T))
  ⟨restore M,restore (HKZ.inverse M)⟩

def Ordered (d : ℕ) (T : Full (Fin d)) : Prop :=
  let r := Fintype.card (Ax d)
  ∃ A : ℕ → ℕ → ℝ, HKZRows r A ∧ SizeReduced r A ∧
    reorder (imPart T) = Enumeration.rows A r * (Enumeration.rows A r)ᵀ

theorem Ordered.frame {T : Full (Fin d)} (h : Ordered d T) : SizedFrame T := by
  obtain ⟨A,hA,hS,hG⟩ := h
  exact ⟨A,order d,hA,hS,order_zero,hG⟩

theorem Ordered.stop {T : Full (Fin d)} (h : Ordered d T) (hp : 1/2 ≤ pivot T) :
    let r := Fintype.card (Ax d)
    ∃ A : ℕ → ℕ → ℝ, Enumeration.ReducedRows r A ∧
      reorder (imPart T) = Enumeration.rows A r * (Enumeration.rows A r)ᵀ := by
  obtain ⟨A,hA,_,hG⟩ := h
  rw [SizedFrame.pivot_eq A (order d) hA order_zero hG] at hp
  exact ⟨A,hA.stop Fintype.card_pos hp,hG⟩

theorem makeBasis_spec {R : Reducer} (hR : Reduces R) (T : Table d)
    (hs : (Table.value T)ᵀ = Table.value T) (hp : Pos (Table.value T)) :
    let S := makeBasis R T
    S.Valid ∧ Ordered d ((complexMat S.U)ᵀ * Table.value T * complexMat S.U) := by
  let G := reorder (Table.imag T)
  let M := R _ G
  have hG : G.map (fun x => (x:ℝ)) = reorder (imPart (Table.value T)) := by
    rw [Table.imag_val]
    rfl
  have hsym : (G.map (fun x => (x:ℝ)))ᵀ = G.map (fun x => (x:ℝ)) := by
    rw [hG]
    ext i j
    exact congrArg (fun A => (A (order d i) (order d j)).im) hs
  have hdef : Definite (G.map (fun x => (x:ℝ))) := by
    rw [hG]
    exact Definite.pull (V:=imPart (Table.value T)) hp (order d)
  obtain ⟨hu,A,hA,hsize,hgram⟩ := hR _ G hsym hdef
  refine ⟨⟨?_,?_⟩,A,hA,hsize,?_⟩
  · change IsUnit (restore M).det
    rw [restore,det_submatrix_equiv_self]
    exact hu
  · change restore (HKZ.inverse M) = (restore M)⁻¹
    rw [HKZ.inverse_eq M hu]
    symm
    apply Matrix.inv_eq_right_inv
    rw [restore,restore,submatrix_mul_equiv,M.mul_nonsing_inv hu]
    ext i j
    simp [Matrix.one_apply]
  · rw [hG] at hgram
    change reorder (imPart ((complexMat (restore M))ᵀ * Table.value T * complexMat (restore M))) = _
    rw [im_congruence]
    have he := congruence_pull (imPart (Table.value T)) (restore M) (order d)
    change congruence (reorder _) (reorder (restore M)) = reorder (congruence _ _) at he
    rw [reorder_restore] at he
    exact he.symm.trans hgram

end ECSolve.Gauss
