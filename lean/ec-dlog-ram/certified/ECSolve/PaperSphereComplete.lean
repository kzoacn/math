import ECSolve.PaperSphereParameters
import ECSolve.PaperFineFinish

namespace ECSolve.FineDigits.Sphere
open ECIdentity Digits Primary TraceCRT.BinaryPT PaperRate PaperRate.LiftedSearch
open Signed.Compress ShortBox.Teich Filter Normalize Normalize.Driver
attribute [local instance] Pullback.colOrder
variable (D : CurveInput)

def ready := room D ∧ fits D
instance : Decidable (ready D) := by unfold ready; infer_instance

theorem eventually_ready : ∀ᶠ q in atTop, ∀ D : CurveInput, D.q = q → ready D := by
  filter_upwards [room_eventually,fits_eventually] with q hr hf
  exact fun C h => ⟨hr C h,hf C h⟩

theorem small_fallback : ∃ k, ∀ D : CurveInput, ¬ready D →
    max 17 (12*oddModulus D+6) ≤ overhead k (bitSpan D.q) := by
  obtain ⟨q₀,hq⟩ := eventually_atTop.1 eventually_ready
  refine ⟨max 17 (12*(2*(q₀+1))+6),fun D hn => ?_⟩
  have hq' : D.q < q₀ := lt_of_not_ge fun h => hn (hq D.q h D rfl)
  have hm := oddModulus_le D
  apply le_trans _ (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Nat.one_lt_two_pow (small_pos (bitSpan_gt_one D.q)).ne') _))
  omega

def guarded (f : Eval D) : Answer × List Batch :=
  if ready D then LiftedSearch.run D (reader D f)
  else (complete D (Count.annihilator D) (Bounds.finiteScan (oddInput D) (oddModulus D)),[])

theorem guarded_correct (f : Eval D) (ok : ready D → Valid D f) :
    let z := guarded D f
    Specification.correctPair D z.1.1 z.1.2 ∧
    z.2.length ≤ overhead 4 (bitSpan D.q) ∧
    ∀ b ∈ z.2, ∃ C q, Within (oddModulus D) q ∧ b = (reader D f C q).2 := by
  unfold guarded
  split
  next h => exact solver D f (fun _ => ok h)
  · rw [Bounds.finiteScan_eq (projected_ready D)]
    have hp := Algorithm.pair_correct D
    rw [Algorithm.run_eq] at hp
    exact ⟨hp,Nat.zero_le _,by simp⟩


def seeds := Degree.seeds (width D) ((oddInput D).presentation.pool (seedCount (width D)))

theorem seeds_ok (hr : ready D) : Chart.Seeds (seeds D) (first (width_pos D)) :=
  Degree.seeds_ok ((oddInput D).presentation.pool_distinct (seed_room D hr.1))
    (((oddInput D).presentation.pool_length (seedCount (width D))).ge) _

noncomputable def compressed (hr : ready D)
    (T : Family.Data (Col (width D)) (oddInput D).presentation.K) (hd : T.F.curve.Δ ≠ 0)
    (h : Col (width D) → ℕ) (c : Edge.Label (width D) → (oddInput D).presentation.Kˣ) (lo hi J : ℕ) :=
  solveSet (oddInput D).presentation (digits _ _ _ (capacity' D)) (forms (radix D) (width_pos D) h)
    (shell (radix D) (width D) lo hi J) T c (size_gt D) (shifts (oddInput D).presentation T hd)
    (RAM.eta (oddInput D).presentation (degree D)) (RAM.eta_ne (oddInput D).presentation hr.2) (A D) (top D) (depth D)

theorem compressed_eq (hr : ready D)
    (T : Family.Data (Col (width D)) (oddInput D).presentation.K) (hd : T.F.curve.Δ ≠ 0) (ht : T.Positions)
    (h : Col (width D) → ℕ) (hh : ∀ i, h i ≤ 6*width D+2)
    (c : Edge.Label (width D) → (oddInput D).presentation.Kˣ) (lo hi J : ℕ) :
    compressed D hr T hd h c lo hi J =
      sumSet (Degree.values T.F c) (digits _ _ _ (capacity' D))
        (forms (radix D) (width_pos D) h) (shell (radix D) (width D) lo hi J) :=
  solveSet_eq (oddInput D).presentation _ _ _ T c (size_gt D) _ _ _ (bounded _ _ hh) ht (input D).hd
    (RAM.eta_inj (oddInput D).presentation hr.2) (enough D _) (Nat.succ_pos _) (input D).hb (spans D) (top_bound D)

end ECSolve.FineDigits.Sphere
