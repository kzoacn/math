import ECSolve.PaperQuotientSplitNewtonSize

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Reassembly
attribute [local instance] Pullback.colOrder
variable {A M g m D Y d n a : ℕ}
    (B : Presentation) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m)
local notation "N₁" => Free.mass l (2*g) (levels L r)

def batch (M D : ℕ) (hb : 2 < n) (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a) (S : Finset (Word n a)) (i : Fin (M+1))
    (p : Grid.Point m (2*g)) :=
  ∑ z ∈ S, (poly B w j v r L l M D hb s V C z p).coeff i.val

theorem batch_bound (hb : 2 < n) (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a) (S : Finset (Word n a)) (i : Fin (M+1))
    (p : Grid.Point m (2*g)) (hp : p ∈ points r L A D) :
    let P := batch B w j v r L l M D hb s V C S i p
    let H := limit n A m D
    P.natDegree ≤ degreeBound B H (axes a m (2*g)) a ∧
      size P ≤ S.card * baseSize B N₁ M ^ costBound H (axes a m (2*g)) a := by
  intro P H
  have he (z : Word n a) := vector_small B N₁ M s V (lifted B N₁ M C)
    (gridVector w j v r L A hb (residue p)) (assignment z p)
    (assignment_bound z p (le_max_left _ _) (fun i => (Free.coord_bound hp i).trans
      (le_max_right _ _))) i.val (Nat.le_of_lt_succ i.isLt)
  constructor
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun z _ => (he z).1)
  · unfold P batch
    rw [← smul_eq_mul,← sum_const]
    exact (size_sum _ _).trans (sum_le_sum fun z _ => (he z).2)

def compressed (M D : ℕ) (hb : 2 < n) (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a) (S : Finset (Word n a)) :
    Data r (Expand.mult w j) L l M D :=
  let H := limit n A m D
  let P := batch B w j v r L l M D hb s V C S
  let T := points r L A D
  let W := T.sup fun p => (Grid.coeff l p).natAbs
  let U := S.card * baseSize B N₁ M ^ costBound H (axes a m (2*g)) a
  let r₀ := degreeBound B H (axes a m (2*g)) a
  { r := r₀
    W := W
    U := U
    S := Scalar.primes r₀ (budget T.card W U)
    P := P
    v := fun i _ => sampled T (signWeight r (Expand.mult w j) L l M) P i
    hs := fun _ h => (Scalar.primes_spec h).1
    hcard := Scalar.primes_count _ _
    hd := fun _ h => by have := (Scalar.primes_spec h).2.1; omega
    hp := fun i p h => (batch_bound B w j v r L l hb s V C S i p h).1
    hw := fun _ h => le_sup (f := fun p => (Grid.coeff l p).natAbs) h
    hu := fun i p h => (batch_bound B w j v r L l hb s V C S i p h).2
    hv := fun _ _ _ _ _ => rfl }

theorem compressed_ok (M D : ℕ) (hb : 2 < n) (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a) (S : Finset (Word n a)) :
    represents B w j v r L l (compressed B w j v r L l M D hb s V C S)
      hb S C (PowerSeries.X^s * V.val) := by
  intro i p hp hg
  change proj B N₁ (batch B w j v r L l M D hb s V C S i p) = _
  rw [batch,map_sum]
  exact sum_congr rfl fun z _ => poly_eq B w j v r L l hb s V C z p hp hg i


variable (u : Word n a) (T : Family.Data (Col a) B.K) (c : Edge.Label a → B.Kˣ)

structure Shift (ε : Degree.Signs a) where
  s : ℕ
  lo : 0 < s
  hi : s ≤ 5
  V : (PowerSeries B.K)ˣ
  eq : ((T.path ε).main (T.seed ε)).t = PowerSeries.X^s * V.val

def shifts (hΔ : T.F.curve.Δ ≠ 0) (ε : Degree.Signs a) : Shift B T ε :=
  Classical.choice (by
    obtain ⟨s,hs,hu,V,hv⟩ := Uniformizer.bounded_order T ε hΔ
    exact ⟨⟨s,hs,hu,V,hv⟩⟩)

def tables (A M D g : ℕ) (hb : 2 < n) (f : ∀ ε, Shift B T ε) : Tables w a A M D g :=
  fun ε i j r => compressed B w j v r _ _ M D hb (f ε).s (f ε).V
    (Expand.branchBases (T.path ε) (T.seed ε) c) (box u i)

theorem tables_ok (A M D g : ℕ) (hb : 2 < n) (f : ∀ ε, Shift B T ε) :
    TableOK B w v u T c (tables B w v u T c A M D g hb f) hb := by
  intro ε i j r
  rw [(f ε).eq]
  exact compressed_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem tables_eq (hb : 2 < n)
    {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (ht : T.Positions) (hΔ : T.F.curve.Δ ≠ 0) (hd : 0 < d) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : 2*order Y d n a ≤ D*((A^2+1)^g)^2) :
    fromTables B w T (order Y d n a)
      (tables B w v u T c A (2*order Y d n a) D g hb (shifts B T hΔ)) =
      sumBoxes (Degree.values T.F c) w v u :=
  fromTables_eq B w v u T c _ hb hv ht hd hA hY hy hc (tables_ok _ _ _ _ _ _ _ _ _ _ _ _)

end ECSolve.FineDigits.Signed.Compress
