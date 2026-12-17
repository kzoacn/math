import ECSolve.PaperQuotientSplitTable
import ECSolve.ScalarCRT

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Expand
attribute [local instance] Pullback.colOrder
variable {A M g m D Y d n a : ℕ}
    (B : Presentation) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m)
local notation "N₁" => Free.mass l (2*g) (levels L r)

def direct (M D : ℕ) (hb : 2 < n)
    (s : Finset (Word n a)) (C : Inputs (PowerSeries B.K) a) (t : PowerSeries B.K) :
    Data r (Expand.mult w j) L l M D :=
  let P := fun (i : Fin (M+1)) (p : Grid.Point m (2*g)) =>
    reprPoly B N₁ (∑ z ∈ s, jetCoeff B i (signedValue (lifted B N₁ M C)
      (cut _ M (series B N₁ t)) (gridVector w j v r L A hb (residue p)) (assignment z p)))
  let S := points r L A D
  let W := S.sup fun p => (Grid.coeff l p).natAbs
  let U := B.degree * precision B N₁
  let T := Scalar.primes (B.degree-1) (budget S.card W U)
  { r := B.degree-1
    W := W
    U := U
    S := T
    P := P
    v := fun i _ => sampled S (signWeight r (Expand.mult w j) L l M) P i
    hs := fun _ h => (Scalar.primes_spec h).1
    hcard := Scalar.primes_count _ _
    hd := fun _ h => by have := (Scalar.primes_spec h).2.1; omega
    hp := fun _ _ _ => Nat.le_sub_one_of_lt (compact_degree _ _ _)
    hw := fun _ h => le_sup (f := fun p => (Grid.coeff l p).natAbs) h
    hu := fun _ _ _ => compact_size _ _ _
    hv := fun _ _ _ _ _ => rfl }

variable (u : Word n a) (T : Family.Data (Col a) B.K) (c : Edge.Label a → B.Kˣ)

def directTables (A M D g : ℕ) (hb : 2 < n) : Tables w a A M D g :=
  fun ε i j r => direct B w j v r _ _ M D hb (box u i)
    (branchBases (T.path ε) (T.seed ε) c) ((T.path ε).main (T.seed ε)).t

theorem direct_ok (A M D g : ℕ) (hb : 2 < n) :
    TableOK B w v u T c (directTables B w v u T c A M D g hb) hb := by
  intro ε i j r k p _ _
  exact proj_repr _ _ _

theorem direct_eq (hb : 2 < n)
    {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (ht : T.Positions) (hd : 0 < d) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : 2*order Y d n a ≤ D*((A^2+1)^g)^2) :
    fromTables B w T (order Y d n a)
      (directTables B w v u T c A (2*order Y d n a) D g hb) =
      sumBoxes (Degree.values T.F c) w v u :=
  fromTables_eq B w v u T c _ hb hv ht hd hA hY hy hc (direct_ok _ _ _ _ _ _ _ _ _ _ _)

end ECSolve.FineDigits.Signed
