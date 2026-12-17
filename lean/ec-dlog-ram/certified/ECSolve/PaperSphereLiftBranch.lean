import ECSolve.PaperSphereLiftChart
import ECSolve.PaperSphereOuter
import ECSolve.PaperSphereForms

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits
section
variable {a n Y d g : ℕ}
variable (B : Presentation) (N M s d₀ : ℕ) (hb : 2 < n)
  (w : Digits.Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
  (q : Fin (Edge.quotientCount w j.val) → Choice g) (A : ℕ)
  (u : List B.K) (rows : List (List B.K))

local notation "L₀" => Newton.Formula.Setup.layout (Edge.ordinaryCount w j.val) q
local notation "m₀" => Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q
local notation "N₀" => Free.mass (allLevel A m₀) (2*g) (levels L₀ q)

def compileForms :=
  let xs := load B M a u rows
  let L := layoutRun (Edge.ordinaryCount w j.val) q
  let t := byOrder (cosetOrder m₀ (2*g)) fun r =>
    let c := Newton.Formula.Setup.decode r
    let F := gridVector w j v q L.val A hb c.val
    let b := byOrder (Newton.Formula.Setup.tagOrder a) fun i =>
      let f := Setup.assemble d g m₀ (F i)
      (⟨f.val, f.cost + (f.val.work+1)*inputCost d a⟩ : Run _)
    let z := table B N M s d₀ xs.val b.val
    (⟨z.val,c.cost+b.cost+z.cost⟩ : Run _)
  (⟨t.val,xs.cost+L.cost+t.cost⟩ : Run _)

end
attribute [local instance] Pullback.colOrder
abbrev ChartRows (a : ℕ) (K : Type) :=
  (ℕ × List K) × List ((Col a × Bool) × List K) ×
    List (Degree.Signs a × List (List K))

variable (B : Presentation) (M A d₀ g : ℕ) (hb : 2 < n)
  (w : Digits.Word Y d) (v : Pullback.Forms n a)
  (t : ChartRows a B.K) (den : ℕ → ℕ) (ε : Degree.Signs a)
  (j : Edge.Step w) (q : Fin (Edge.quotientCount w j.val) → Choice g)

local notation "L₀" => Newton.Formula.Setup.layout (Edge.ordinaryCount w j.val) q
local notation "m₀" => Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q
local notation "N₀" => Free.mass (allLevel A m₀) (2*g) (levels L₀ q)

def branchTable :=
  let N := den m₀^(2*g)*(A^2+1)^Free.count (2*g) (levels L₀ q)
  compileForms B N M t.1.1 d₀ hb w j v q A t.1.2 (Degree.System.fetch t.2.2 ε)

def branchData :=
  bases B d₀ w j q (a := a) (branchTable B M A d₀ g hb w v t den ε j q).val

theorem branchData_eq (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a)
    (hx : Correct B M (load B M a t.1.2 (Degree.System.fetch t.2.2 ε)).val V C)
    (hden : den m₀ = (allLevel A m₀).D) (hd : d₀+1 < B.q)
    (i : Fin (d₀+1)) (r : Coset m₀ (2*g)) (ℓ : ℕ) (x : ZMod ℓ) :
    branchData B M A d₀ g hb w v t den ε j q i r ℓ x =
      localBases B w j v q L₀ (allLevel A m₀) hb t.1.1 V C M
        (unitOf B N₀ (eta B d₀ i) (eta_ne B hd i)) r x := by
  funext z
  simp only [branchData,branchTable,hden,compileForms,byOrder_val,decode_val,layoutRun,
    Setup.assemble,bases,reduceAt_eq]
  exact congrArg (Polynomial.eval₂ (Int.castRingHom (ZMod ℓ)) x)
    (table_eq B N₀ M t.1.1 _ _ V C hx (Free.mass_pos _ _) hd i z)

end ECSolve.ShortBox.Teich.RAM
