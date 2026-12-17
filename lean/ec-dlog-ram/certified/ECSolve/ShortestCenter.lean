import DLog.MeasuredShortest

/-!
# Leading principal blocks in rational enumeration

The last rows of the inverses of all leading blocks suffice for every
enumeration center. They also give the list of squared lengths. All formulas
below use the original Gram entries and at most two nested finite sums.
-/

namespace ECSolve.Shortest

open Matrix DLog DLog.RationalCenters
open DLog.RationalGeometry (QMat QV inverse)

variable {n : ℕ}

/-- The block ending in column `k`, inclusive. -/
def leading (G : QMat n) (k : Fin n) : QMat (k.val + 1) :=
  G.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)

def lastRow (G : QMat n) (k : Fin n) (i : Fin (k.val + 1)) : ℚ :=
  inverse (leading G k) (Fin.last k.val) i

def rows (G : QMat n) : List (List ℚ) :=
  List.ofFn fun k => List.ofFn (lastRow G k)

def squared (G : QMat n) (k : Fin n) : ℚ :=
  (lastRow G k (Fin.last k.val))⁻¹

theorem squares_eq (G : QMat n) :
    blockSq G = (List.ofFn (squared G)).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockSq, ih, List.ofFn_succ', List.concat_eq_append, List.reverse_concat]
    rfl

theorem squares_length (G : QMat n) : (blockSq G).length = n := by
  rw [squares_eq, List.length_reverse, List.length_ofFn]

/-- A zero fallback keeps the coordinate expression total for all suffixes. -/
def column (G : QMat n) (i : Fin n) (j : ℕ) : ℚ :=
  if h : j < n then G i ⟨j,h⟩ else 0

def shift (G : QMat n) (k : Fin n) (i : Fin (k.val + 1)) (z : List ℤ) : ℚ :=
  ∑ j ∈ Finset.range z.length, column G (i.castLE k.isLt) (k.val + 1 + j) * (z.getD j 0 : ℚ)

private theorem shift_append (G : QMat (n+1)) (k : Fin n) (i : Fin (k.val+1))
    (z : List ℤ) (a : ℤ) (h : k.val + 1 + z.length = n) :
    shift G k.castSucc i (z ++ [a]) =
      shift (minor G) k i z + G (i.castLE k.isLt).castSucc (Fin.last n) * a := by
  rw [shift, shift, List.length_append, List.length_singleton, Finset.sum_range_succ]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hjn : k.val + 1 + j < n := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj',
      List.getD_eq_getElem?_getD, column, column,
      dif_pos (show k.castSucc.val + 1 + j < n + 1 from Nat.lt_succ_of_lt hjn), dif_pos hjn]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
      Nat.sub_self, show k.castSucc.val + 1 + z.length = n from h, column, dif_pos (Nat.lt_succ_self _)]
    rfl

private theorem center_shift (G : QMat n) (v : QV n) (z : List ℤ)
    (k : Fin n) (h : k.val + 1 + z.length = n) :
    blockCenter G v (fun _ => 0) z =
      - ∑ i, lastRow G k i * (shift G k i z + v (i.castLE k.isLt)) := by
  induction z using List.reverseRecOn generalizing n with
  | nil =>
    cases n with
    | zero => exact Fin.elim0 k
    | succ n =>
      have hk : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; simp at h; omega)
      subst k
      simp only [blockCenter, List.reverse_nil, shift, List.length_nil, Finset.range_zero,
        Finset.sum_empty, zero_add]
      rfl
  | append_singleton z a ih =>
    cases n with
    | zero => exact Fin.elim0 k
    | succ n =>
      have h' : k.val + 1 + z.length = n := by
        rw [List.length_append, List.length_singleton] at h
        omega
      let t : Fin n := ⟨k.val, by omega⟩
      have ht : t.val + 1 + z.length = n := h'
      rw [blockCenter, List.reverse_concat]
      simp only [List.reverse_reverse]
      rw [ih (minor G) (update G v a) t ht]
      change _ = - ∑ i, lastRow G t.castSucc i *
        (shift G t.castSucc i (z ++ [a]) + v (i.castLE t.castSucc.isLt))
      apply congrArg Neg.neg
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [shift_append G t i z a ht, add_assoc]
      rfl

def center (G : QMat n) : List ℤ → ℚ :=
  blockCenter G 0 (fun _ => 0)

/-- A nonterminal prefix leaves exactly `k+1` columns free. -/
theorem center_eq (G : QMat n) (z : List ℤ) (k : Fin n)
    (h : k.val + 1 + z.length = n) :
    center G z = - ∑ i, lastRow G k i * shift G k i z := by
  simp only [center, center_shift G 0 z k h, Pi.zero_apply, add_zero]

theorem squares_pos {G : QMat n} (hg : GramMatrix.Valid G) :
    ∀ q ∈ blockSq G, 0 < q := by
  obtain ⟨F,hf,he⟩ := hg
  obtain ⟨U,hu,hp⟩ := Triangular.triangularize hf
  exact (blockSq_spec hp (G := G) (by rw [he, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul])).1

end ECSolve.Shortest
