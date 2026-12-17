import ECSolve.PaperSphereCRTBudget
import ECSolve.PaperSphereLiftRecover
import ECSolve.PaperSphereReadout
import ECSolve.PaperSphereCRTNode
namespace ECSolve.ShortBox.Teich.RAM
open FineDigits
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Signed Signed.Compress
open scoped Classical
attribute [local instance] Pullback.colOrder
variable {A g m Y d a d₀ : ℕ}
    (B : Presentation) (w : Digits.Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (R lo hi J : ℕ)

open SphereOuter
variable (v : Pullback.Forms (Sphere.alphabet R a) a) (hb : 2 < Sphere.alphabet R a)
    (s : ℕ) (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a)
    (M D : ℕ)
local notation "N₁" => Free.mass l (2*g) (levels L r)
variable (η : Fin (d₀+1) → B.K) (hη : ∀ i, η i ≠ 0)
    (data : Fin (d₀+1) → Coset m (2*g) → ∀ ℓ, ZMod ℓ → SlotsFor a m g → ZMod ℓ)

def unpackValue (N : ℕ) (x : Word) := unpack B N (store B.degree (parameters B N).1 x)

theorem unpack_value (N : ℕ) (hn : 0 < N) (P : Polynomial (RingAt B N)) (i : Fin (M+1))
    (x : Word) (hx : value B N x = P.coeff i.val) :
    unpackValue B N x = coefficient B i (jetRecover B N M (cut _ M (P : PowerSeries _))) := by
  apply unpack_jet B N hn
  rw [← hx,value,repr_proj]
  apply decode_store B N (congrArg Prod.fst (parameters_eq B N hn)) _ _ (decode_lt B x)
  intro i hi
  simp [coeff_decode,hi]

open TraceRead
def part : Run (Vector B.K (M+1)) :=
  let crt := Setup.tab fun i => SphereCRT.run B w j r L l R a D lo hi J M (data i)
  let z := rebuild B N₁ η (auxDegree B (Sphere.alphabet R a) a A m D g) (M+1)
    crt.val
  ⟨Vector.ofFn fun i => unpackValue B N₁ z.val[i.val],
    crt.cost + z.cost + (M+1)*(parameterWork B.degree (N₁).log2 + scalarWork B.degree B.p.log2 (N₁).log2 0 0)⟩

theorem part_eq (hA : 0 < A) (hJ : J ≤ Sphere.radius R a)
    (he : ∀ i c ℓ x, data i c ℓ x = localBases B w j v r L l hb s V C M
      (unitOf B N₁ (η i) (hη i)) c x) (i : Fin (M+1)) :
    (part B w j r L l R lo hi J M D η data).val[i.val] =
      coefficient B i (readOuter B w j r L l M (SphereOuter.recover B w j r L l R lo hi J M D η data)) := by
  simp only [part,Vector.getElem_ofFn,Setup.tab_val,SphereCRT.run_val]
  exact unpack_value B M N₁ (Free.mass_pos _ _) _ i _
    (recover_eq B w j r L l R lo hi J v hb s V C M D η hη data hA hJ he i i.isLt)

variable {I : Type} {n : ℕ}
def gatherRows (e : Fin n ≃ I) (f : I → Run (Vector B.K (M+1))) : Run (Vector B.K (M+1)) :=
  let t := Setup.byOrder e f
  ⟨Vector.ofFn fun i => ∑ k : Fin n, (t.val (e k))[i.val],t.cost + (M+1)*(n+1)⟩

theorem gather_eq [Fintype I] (e : Fin n ≃ I) (f : I → Run (Vector B.K (M+1))) (i : Fin (M+1)) :
    (gatherRows (a := a) B R M e f).val[i.val] = ∑ k, (f k).val[i.val] := by
  simp only [gatherRows,Vector.getElem_ofFn,Setup.byOrder_val]
  exact e.sum_comp (fun k => (f k).val[i.val])

def choices (n g : ℕ) : Fin ((g+2)^n) ≃ (Fin n → Choice g) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) (finSuccEquiv _))

variable (A : ℕ) (tables : SphereOuter.Data w a g d₀)
def collect (ε : Degree.Signs a) :=
  gatherRows (a := a) B R M (Equiv.refl (Edge.Step w)) fun j =>
    gatherRows (a := a) B R M (choices (Edge.quotientCount w j.val) g) fun r =>
      part B w j r (Setup.layout (Edge.ordinaryCount w j.val) r)
        (allLevel A _) R lo hi J M D η (tables ε j r)

open Expand
variable (T : Family.Data (Col a) B.K) (c : Edge.Label a → B.Kˣ) (f : ∀ ε, Shift B T ε)
theorem collect_eq (hA : 0 < A) (hJ : J ≤ Sphere.radius R a)
    (he : SphereOuter.Correct B w R v T c hb f η hη A M tables) (ε : Degree.Signs a) (i : Fin (M+1)) :
    (collect B w R lo hi J M D η A tables ε).val[i.val] =
      coefficient B i (SphereOuter.branch B w R lo hi J η A M D tables ε) := by
  simp only [collect,gather_eq,SphereOuter.branch,map_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  exact part_eq B w j r _ _ R lo hi J v hb (f ε).s (f ε).V
    (branchBases (T.path ε) (T.seed ε) c) M D η hη _ hA hJ (he ε j r) i

end ECSolve.ShortBox.Teich.RAM
