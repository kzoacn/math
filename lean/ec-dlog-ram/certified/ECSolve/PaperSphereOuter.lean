import ECSolve.PaperSphereOuterSample

noncomputable section
namespace ECSolve.FineDigits.SphereOuter
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Signed Signed.Compress Expand
open scoped Classical
attribute [local instance] Pullback.colOrder
variable {A g Y d a M D R lo hi J d₀ : ℕ}
    (B : Presentation) (w : Word Y d)

abbrev Data (a g d₀ : ℕ) :=
  (ε : Degree.Signs a) → (j : Edge.Step w) → (r : Fin (Edge.quotientCount w j.val) → Choice g) →
    Fin (d₀+1) → Coset (Setup.dim (Edge.ordinaryCount w j.val) r) (2*g) →
    ∀ ℓ, ZMod ℓ → SlotsFor a (Setup.dim (Edge.ordinaryCount w j.val) r) g → ZMod ℓ

variable (R lo hi J : ℕ) (v : Pullback.Forms (Sphere.alphabet R a) a)
    (T : Family.Data (Col a) B.K) (c : Edge.Label a → B.Kˣ)
    (hb : 2 < Sphere.alphabet R a) (f : ∀ ε, Shift B T ε)
    (η : Fin (d₀+1) → B.K) (hη : ∀ i, η i ≠ 0)
    (A M D : ℕ) (data : Data w a g d₀)

def Correct : Prop :=
  ∀ (ε : Degree.Signs a) (j : Edge.Step w) (r : Fin (Edge.quotientCount w j.val) → Choice g) (i : Fin (d₀+1)) (u : Coset (Setup.dim (Edge.ordinaryCount w j.val) r) (2*g)) (ℓ : ℕ) (x : ZMod ℓ),
    let L := Setup.layout (Edge.ordinaryCount w j.val) r
    let l := allLevel A (Setup.dim (Edge.ordinaryCount w j.val) r)
    let N := Free.mass l (2*g) (levels L r)
    data ε j r i u ℓ x = localBases B w j v r L l hb (f ε).s (f ε).V
      (branchBases (T.path ε) (T.seed ε) c) M (unitOf B N (η i) (hη i)) u x

def branch (ε : Degree.Signs a) :=
  ∑ j : Edge.Step w, ∑ r : Fin (Edge.quotientCount w j.val) → Choice g,
    let L := Setup.layout (Edge.ordinaryCount w j.val) r
    let l := allLevel A (Setup.dim (Edge.ordinaryCount w j.val) r)
    readOuter B w j r L l M (recover B w j r L l R lo hi J M D η (data ε j r))

theorem branch_eq (hA : 0 < A) (hJ : J ≤ Sphere.radius R a)
    (he : Correct B w R v T c hb f η hη A M data) (ε : Degree.Signs a) :
    branch B w R lo hi J η A M D data ε =
      branchSet B w v (Sphere.shell R a lo hi J) T c hb f η hη A M D g ε := by
  unfold branch branchSet
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  dsimp only
  exact congrArg (readOuter B w j r _ _ M)
    (recover_eq B w j r _ _ R lo hi J v hb (f ε).s (f ε).V
      (branchBases (T.path ε) (T.seed ε) c) M D η hη (data ε j r) hA hJ (he ε j r))


def output (ε : Degree.Signs a) :=
  List.ofFn fun i : Fin (M+1) => PowerSeries.coeff i.val
    (reprSeries M (branch B w R lo hi J η A M D data ε))

def solve :=
  let k := order Y d (Sphere.alphabet R a) a
  Degree.System.evaluate (Columns.indices a) k T.y₀ (columns B T (2*k))
    (output B w R lo hi J η A (2*k) D data)

theorem solve_eq {ha : 0 < a} {h : Col a → ℕ} (hv : BoundedForms ha h w v)
    (ht : T.Positions) (hd : 0 < d) (hinj : Function.Injective η)
    (hen : Enough w (Sphere.alphabet R a) a A (2*order Y d (Sphere.alphabet R a) a) D g d₀)
    (hA : 0 < A) (hY : Odd Y) (hy : Y ≤ (A^2+1)^g)
    (hc : 2*order Y d (Sphere.alphabet R a) a ≤ D*((A^2+1)^g)^2)
    (hJ : J ≤ Sphere.radius R a)
    (he : Correct B w R v T c hb f η hη A (2*order Y d (Sphere.alphabet R a) a) data) :
    solve B w R lo hi J T η A D data =
      sumSet (Degree.values T.F c) w v (Sphere.shell R a lo hi J) := by
  rw [← solveSet_eq B w v _ T c hb f η hη hv ht hd hinj hen hA hY hy hc]
  unfold solve solveSet
  dsimp only
  refine congrArg (Degree.System.evaluate _ _ _ _) (funext fun ε => ?_)
  unfold output outputSet
  rw [show branch B w R lo hi J η A (2*order Y d (Sphere.alphabet R a) a) D data =
      branchSet B w v (Sphere.shell R a lo hi J) T c hb f η hη A
        (2*order Y d (Sphere.alphabet R a) a) D g from
      funext (branch_eq B w R lo hi J v T c hb f η hη A _ D data hA hJ he)]

end ECSolve.FineDigits.SphereOuter
