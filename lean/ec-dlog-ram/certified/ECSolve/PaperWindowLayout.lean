import ECSolve.PaperWindowCall

namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication

abbrev span (m n : ℕ) := m + n*(m+m)

def splitPath (m n : ℕ) : Lattice (n*(m+m)) ≃ Trail m n :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl ℤ)).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => (Fin.appendEquiv m m).symm))

def splitVars (m n : ℕ) : Lattice (span m n) ≃ Variables m n :=
  (Fin.appendEquiv m _).symm.trans (Equiv.prodCongr (Equiv.refl _) (splitPath m n))

variable {Z : Type} {l d m n N : ℕ}

def layout (m n : ℕ) (E : Lattice l ≃ Z) :
    Lattice (span m n+l) ≃ Variables m n × Z :=
  (Fin.appendEquiv _ _).symm.trans (Equiv.prodCongr (splitVars m n) E)

def headRow (m n l : ℕ) : Row (span m n+l) m :=
  fun i => Aff.coord ((i.castAdd (n*(m+m))).castAdd l)

def tailRows (m n l : ℕ) : Path (span m n+l) m n :=
  fun j =>
    (fun i => Aff.coord ((Fin.natAdd m (finProdFinEquiv (j,i.castAdd m))).castAdd l),
     fun i => Aff.coord ((Fin.natAdd m (finProdFinEquiv (j,Fin.natAdd m i))).castAdd l))

def modeRows (n : ℕ) (X Y : Row (span (d+d) n+l) d) : Modes d (span (d+d) n+l) :=
  ⟨X,Y,fun i => headRow (d+d) n l (i.castAdd d),
    fun i => headRow (d+d) n l (Fin.natAdd d i)⟩

variable (E : Lattice l ≃ Z) (v : Lattice (span m n+l))

theorem headRow_eq (i : Fin m) :
    (headRow m n l i).eval (embed v) = (layout m n E v).1.1 i := by
  rw [headRow,Aff.eval_coord]
  rfl

theorem tailRows_left (j : Fin n) (i : Fin m) :
    ((tailRows m n l j).1 i).eval (embed v) = ((layout m n E v).1.2 j).1 i := by
  simp only [tailRows,Aff.eval_coord]
  rfl

theorem tailRows_right (j : Fin n) (i : Fin m) :
    ((tailRows m n l j).2 i).eval (embed v) = ((layout m n E v).1.2 j).2 i := by
  simp only [tailRows,Aff.eval_coord]
  rfl

def extendAff (k : ℕ) (f : Aff l) : Aff (k+l) := ⟨Fin.append 0 f.a,f.b⟩

def extendQuad (k : ℕ) (Q : Quad l) : Quad (k+l) :=
  ⟨Fin.append 0 (fun i => Fin.append 0 (Q.A i)),Fin.append 0 Q.b,Q.c⟩

def extendSquares (k : ℕ) (S : Squares l N) : Squares (k+l) N :=
  ⟨S.weight,fun i => extendAff k (S.form i)⟩

def rest (k : ℕ) (x : Lattice (k+l)) : Lattice l := fun i => x (Fin.natAdd k i)

variable (k : ℕ) (x : Lattice (k+l))

theorem extendAff_eq (f : Aff l) :
    (extendAff k f).eval (embed x) = f.eval (embed (rest k x)) := by
  simp only [Aff.eval,extendAff,dot,vec,Fin.sum_univ_add,Fin.append_left,
    Fin.append_right,Pi.zero_apply,Rat.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

theorem extendQuad_eq (Q : Quad l) :
    (extendQuad k Q).eval (embed x) = Q.eval (embed (rest k x)) := by
  simp only [Quad.eval,extendQuad,parent,bil,RatForm.axes,dot,vec,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right,Pi.zero_apply,Rat.cast_zero,zero_mul,
    Finset.sum_const_zero,zero_add]
  rfl

theorem extendSquares_eq (S : Squares l N) :
    (extendSquares k S).energy (embed x) = S.energy (embed (rest k x)) := by
  simp only [Squares.energy,extendSquares,extendAff_eq]

open ECIdentity.ShortWindow
variable (S : Squares l N) (Q : Quad l) (A B : Row l d)
    (ε D : ℚ) (M : ℕ) (b : Fin d → Bool)
    (e w : ℕ) (a c : Vec (d+d))
    (i : ((Expansion.expand (build ℂ (d+d) n e)).intervals a c).ι)

noncomputable def sample (p r : ℕ) :=
  let k := span (d+d) n
  let F := modeRows (l := l) n (fun j => extendAff k (A j)) (fun j => extendAff k (B j))
  branchCall (extendSquares k S) (extendQuad k Q) ε D M b F e w a c i
    (headRow (d+d) n l) (tailRows (d+d) n l) p r

theorem sample_error (u : Z → ℂ) (X Y : Z → Fin d → ℝ) (p r : ℕ)
    (he : 0 ≤ ε) (hs : Summable fun j => ‖u j‖) (hr : ∑' j, ‖u j‖ ≤ 2^r)
    (hw : ∀ j, 0 ≤ S.weight j)
    (hu : ∀ v, u (E v) = factor (S.energy (embed v)) (Q.eval (embed v)))
    (hx : ∀ v j, (A j).eval (embed v) = X (E v) j)
    (hy : ∀ v j, (B j).eval (embed v) = Y (E v) j) :
    ‖toC (sample S Q A B ε D M b e w a c i p r) -
      Endpoint.contribution ((Expansion.expand (build ℂ (d+d) n e)).intervals a c)
        (Endpoint.kernel u X Y ε D M b) w i‖ ≤ 1/(2:ℝ)^p := by
  apply branchCall_error _ _ u X Y ε D M b _ (layout (d+d) n E) e w a c i _ _ p r
    he hs hr hw
  · intro v
    rw [extendSquares_eq,extendQuad_eq]
    exact hu _
  · intro v j
    simp only [modeRows,extendAff_eq]
    exact hx _ j
  · intro v j
    simp only [modeRows,extendAff_eq]
    exact hy _ j
  · exact fun v j => headRow_eq E v (j.castAdd d)
  · exact fun v j => headRow_eq E v (Fin.natAdd d j)
  · exact headRow_eq E
  · exact tailRows_left E
  · exact tailRows_right E

end ECSolve.ShortBox.Window
