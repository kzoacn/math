import ECSolve.GaussTrack

/-!
# Bounded iteration of rational Gram reduction and partial Poisson transforms

One recursive call handles one choice of integer basis. A failed
threshold test appends a centering move and a Poisson move. The
iteration limit is shared by all plans. The integer count returned with
the trace accumulates the subroutine charges in these calls.
-/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix

abbrev Measured := ∀ r : ℕ, Matrix (Fin r) (Fin r) ℚ → Matrix (Fin r) (Fin r) ℤ × ℕ

def project (R : Measured) : Reducer := fun r G => (R r G).1

noncomputable def reductionLimit (r : ℕ) := (32:ℝ)^r * Real.sqrt r ^ r

structure Correct (R : Measured) : Prop where
  reduces : Reduces (project R)
  cost : ∀ (r : ℕ) (G : Matrix (Fin r) (Fin r) ℚ),
    (G.map (fun x => (x:ℝ)))ᵀ = G.map (fun x => (x:ℝ)) →
    Definite (G.map (fun x => (x:ℝ))) →
    ((R r G).2:ℝ) ≤ reductionLimit r

variable {d : ℕ} {R : Measured}

def frame (R : Measured) (t : Trace d) : Trace d × ℕ :=
  let data := R _ (reorder (Table.imag t.table))
  let S := Basis.mk (restore data.1) (restore (HKZ.inverse data.1))
  (t.basis S,data.2)

theorem frame_spec {E : Context d} {t : Trace d} (hR : Correct R) (g : Trace.Good E .ready t) :
    Trace.Good E .framed (frame R t).1 ∧
    Ordered d (Table.value (frame R t).1.table) ∧
    ((frame R t).2:ℝ) ≤ reductionLimit (Fintype.card (Ax d)) := by
  obtain ⟨hs,hp⟩ := g.properties
  obtain ⟨hu,hord⟩ := makeBasis_spec hR.reduces t.table hs hp
  refine ⟨g.basis hu hord,?_,?_⟩
  · change Ordered d (Table.value (Table.basis _ t.table))
    rw [Table.basis_val]
    exact hord
  · apply hR.cost
    · have he : (reorder (Table.imag t.table)).map (fun x => (x:ℝ)) =
          reorder (imPart (Table.value t.table)) := by rw [Table.imag_val]; rfl
      rw [he]
      ext i j
      exact congrArg (fun A => (A (order d i) (order d j)).im) hs
    · have he : (reorder (Table.imag t.table)).map (fun x => (x:ℝ)) =
          reorder (imPart (Table.value t.table)) := by rw [Table.imag_val]; rfl
      rw [he]
      exact Definite.pull (V:=imPart (Table.value t.table)) hp (order d)

/-- On an invalid input the iteration is still total. -/
def loop (R : Measured) : ℕ → Trace d → Trace d × ℕ
  | 0,t => (t,0)
  | fuel+1,t =>
    let step := frame R t
    if 1/2 ≤ (Table.head step.1.table).2 then step
    else
      let more := loop R fuel step.1.shift.rotate
      (more.1,step.2 + more.2)

structure Finished (E : Context d) (t : Trace d) : Prop where
  good : t.Good E .framed
  order : Ordered d (Table.value t.table)
  stop : 1/2 ≤ pivot (Table.value t.table)

theorem loop_spec {E : Context d} (hR : Correct R) (fuel : ℕ) (t : Trace d)
    (g : Trace.Good E .ready t) (hf : E.cap < t.poles.length + fuel) :
    Finished E (loop R fuel t).1 ∧
      ((loop R fuel t).2:ℝ) ≤ fuel * reductionLimit (Fintype.card (Ax d)) := by
  induction fuel generalizing t with
  | zero =>
    have := g.bounds.1
    omega
  | succ fuel ih =>
    obtain ⟨hstep,ho,hc⟩ := frame_spec hR g
    rw [loop]
    dsimp only
    split
    next h =>
      refine ⟨⟨hstep,ho,(Table.stop _).mp h⟩,hc.trans ?_⟩
      exact le_mul_of_one_le_left (by unfold reductionLimit; positivity)
        (by exact_mod_cast (Nat.succ_pos fuel : 1 ≤ fuel+1))
    next h =>
      have hp := lt_of_not_ge (mt (Table.stop _).mpr h)
      have hlen : ((frame R t).1.shift.rotate).poles.length = t.poles.length+1 := rfl
      obtain ⟨hgood,hcost⟩ := ih _ (hstep.shift hp).rotate (by rw [hlen];omega)
      refine ⟨hgood,?_⟩
      dsimp only
      rw [Nat.cast_add,Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
      exact add_le_add hc hcost

open BinaryEC.Smoothing

variable {A : ZMat d} {m P n p B I : ℕ} {b : Ax d → ℕ}
  {c : Plan (depth P b)}

/-- Instantiate the prefix bounds at the actual integer input. -/
noncomputable def limits (h : Budget n p (Fintype.card (Ax d)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I) (c : Plan (depth P b)) : Context d where
  T₀ := initial A m b (codes c)
  symm := initial_symm _ hs _ _ _
  pos := initial_pos _ _ _ _ hb (codes_pos c)
  q := operandBits (Fintype.card (Ax d)) P I
  h := periodBits (Fintype.card (Ax d)) P I
  cap := 4*P
  control hv := ⟨(hv.heights h hs hA hb hB).1,(hv.heights h hs hA hb hB).2.shared⟩
  basis := by
    intro k T M N hv U hu hf
    exact hv.basis_bits h hs hA hb hB hu hf
  shift hv := hv.shift_bits h hs hA hb hB

def prepare (R : Measured) (A : ZMat d) (m : ℕ) (b : Ax d → ℕ) (P : ℕ)
    {K : Ax d → ℕ} (c : Plan K) : Trace d × ℕ :=
  loop R (4*P+1) (Trace.begin (Table.first A m b (codes c)))

theorem prepare_spec (hR : Correct R) (h : Budget n p (Fintype.card (Ax d)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I) (c : Plan (depth P b)) :
    Finished (limits h hs hb hB hA c) (prepare R A m b P c).1 ∧
      ((prepare R A m b P c).2:ℝ) ≤ ((4*P+1:ℕ):ℝ) * reductionLimit (Fintype.card (Ax d)) :=
  loop_spec hR _ _ (Trace.Good.start (Table.first_val _ _ _ _))
    (by change 4*P < 0+(4*P+1); omega)

theorem Finished.witness {t : Trace d} {h : Budget n p (Fintype.card (Ax d)) B m P}
    {hs : Aᵀ=A} {hb : ∀ i, 0 < b i} {hB : ∀ i, b i ≤ B}
    {hA : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I}
    (hf : Finished (limits h hs hb hB hA c) t) :
    ∃ (D : FinalBasis A m b c) (run : Run D), D.T = Table.value t.table ∧
      D.k = t.poles.length ∧ run.C = scalar t.poles ∧ run.F = action t.path := by
  obtain ⟨M,N,hv,ht⟩ := hf.good.certified
  let D : FinalBasis A m b c :=
    ⟨t.poles.length,Table.value t.table,M,N,hv.chain,hf.order.frame.stop hf.stop⟩
  have hm : 0 < m := by exact_mod_cast h.denom
  have hd : 0 < (imPart (initial A m b (codes c))).det := by
    rw [initial_im,det_diagonal]
    exact Finset.prod_pos (fun i _ => pow_pos
      (div_pos (by exact_mod_cast codes_pos c i) (by exact_mod_cast hb i)) _)
  have hvalid := D.chain.valid (initial_symm _ hs _ _ _) (initial_cleared _ _ _ _ hm hb) hd
  let run : Run D :=
    ⟨scalar t.poles,action t.path,ht,
      ht.amplitude.bound (fun i => Nat.mul_pos hm (pow_pos (hb i) _)) hvalid.den,
      initial_step_count A hs m b _ hm hb (codes_pos c) D.chain⟩
  exact ⟨D,run,rfl,rfl,rfl,rfl⟩

end ECSolve.Gauss
