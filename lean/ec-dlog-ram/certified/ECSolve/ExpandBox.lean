import ECIdentity.Joint

/-!
# Rectangular coordinates for products of theta factors

The five coordinate blocks are concatenated in the order of the
digit, theta, and three quotient indices.  The lower endpoints and
lengths include the case of an empty box.
-/

namespace ECSolve.Expand

open Finset ECIdentity.Joint ECIdentity.Digits

variable {B d h k : ℕ}

/-- Explicitly concatenate the five blocks, with no choice of enumeration. -/
def axisEquiv (d h k : ℕ) : Axis d h k ≃ Fin (d+h+3*k) :=
  let e₂ : Fin k ⊕ Fin k ≃ Fin (k+k) := finSumFinEquiv
  let e₃ := (Equiv.sumCongr (Equiv.refl (Fin k)) e₂).trans finSumFinEquiv
  let e₄ := (Equiv.sumCongr (Equiv.refl (Fin h)) e₃).trans finSumFinEquiv
  ((Equiv.sumCongr (Equiv.refl (Fin d)) e₄).trans finSumFinEquiv).trans
    (finCongr (by omega))

def lo (K h : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d) (l : Fin d)
    (i : Axis d h k) : ℤ :=
  (limits K h b s u l i).1

def len (K h : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d) (l : Fin d)
    (i : Axis d h k) : ℕ :=
  ((limits K h b s u l i).2 - lo K h b s u l i).toNat

theorem box_eq (K h : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d) (l : Fin d) :
    flatBox K h b s u l = Fintype.piFinset (fun i =>
      Ico (lo K h b s u l i) (lo K h b s u l i + (len K h b s u l i : ℤ))) := by
  ext z
  simp only [flatBox, Fintype.mem_piFinset, interval, mem_Ico, len, lo]
  apply forall_congr'
  intro i
  omega

theorem len_le {b : Fin k → ℕ} (hb : ∀ j, b j ≤ B)
    (K h : ℕ) (s : Mode k) (u : Word B d) (l : Fin d) (i : Axis d h k) :
    len K h b s u l i ≤ 2*K+B+2 := by
  simpa only [interval, Int.card_Ico, len, lo] using side_bound hb K s u l i

theorem lo_bound (K h : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d) (l : Fin d)
    (i : Axis d h k) : (lo K h b s u l i).natAbs ≤ K+B := by
  have := (u l).isLt
  rcases i with i|i|i|i|i
  · have := (u i).isLt
    simp only [lo, limits, Sum.elim_inl, digitLimits]
    split_ifs <;> simp only <;> omega
  · simp only [lo, limits, Sum.elim_inl, Sum.elim_inr]
    omega
  · simp only [lo, limits, Sum.elim_inl, Sum.elim_inr, firstLimits]
    split <;> simp only <;> omega
  · simp only [lo, limits, Sum.elim_inl, Sum.elim_inr, secondLimits]
    split <;> simp only <;> omega
  · simp only [lo, limits, Sum.elim_inr, thirdLimits]
    split <;> simp only <;> omega

/-- Undo the coordinate embedding. Any fallback digit suffices
outside the image. -/
def readPoint (u : Word B d) (z : Axis d h k → ℤ) : Point B d h k :=
  ((fun i => if h : (z (.inl i)).toNat < B then ⟨_,h⟩ else u i),
   (fun i => z (.inr (.inl i))),
   (fun i => (z (.inr (.inr (.inl i))),
     (z (.inr (.inr (.inr (.inl i))))).toNat,
     (z (.inr (.inr (.inr (.inr i))))).toNat)))

theorem read_joint (u : Word B d) (p : Point B d h k) : readPoint u (jointVec p) = p := by
  simp [readPoint, jointVec, digitsVec]

theorem joint_read (K : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d) (l : Fin d)
    (z : Axis d h k → ℤ) (hz : z ∈ flatBox K h b s u l) :
    jointVec (readPoint u z) = z := by
  obtain ⟨p,_,rfl⟩ := flat_preimage K b s u l z hz
  rw [read_joint]

end ECSolve.Expand
