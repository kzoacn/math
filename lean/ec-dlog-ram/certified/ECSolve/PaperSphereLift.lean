import ECSolve.PaperUniformizerLiftParams
import ECSolve.PaperQuotientSplitNewtonCRT

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits
variable {a n Y d g : ℕ}
variable (B : Presentation) (N M s d₀ : ℕ) (hb : 2 < n)
  (w : Digits.Word Y d) (j : Edge.Step w) (ha : 0 < a) (h : Col a → ℕ)
  (q : Fin (Edge.quotientCount w j.val) → Choice g) (A : ℕ)
  (u : List B.K) (rows : List (List B.K))

local notation "L₀" => Newton.Formula.Setup.layout (Edge.ordinaryCount w j.val) q
local notation "m₀" => Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q
local notation "N₀" => Free.mass (allLevel A m₀) (2*g) (levels L₀ q)

def reduceAt (ℓ : ℕ) (x : ZMod ℓ) (b : Word) : ℕ → ZMod ℓ
  | 0 => 0
  | k+1 => (b k : ZMod ℓ) * x^k + reduceAt ℓ x b k

theorem reduceAt_eq (ℓ : ℕ) (x : ZMod ℓ) (b : Word) (k : ℕ) :
    reduceAt ℓ x b k = Polynomial.eval₂ (Int.castRingHom _) x (polyAt k b) := by
  induction k with
  | zero => simp [reduceAt,polyAt]
  | succ k ih =>
    rw [reduceAt,ih,polyAt,polyAt,sum_range_succ,Polynomial.eval₂_add,
      Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow,add_comm]
    rfl

/-- One reduction scans the extension basis and uses powers of degree
at most B.degree. Allow a full address-table and coset-index scan. -/
def reductionWork (r slots cosets : ℕ) := 128*(r+1)^2*(slots+1)*(cosets+1)

@[noinline] def cacheBases {m : ℕ} (ℓ : ℕ) (x : ZMod ℓ)
    (t : Address a (axes a m (2*g)) → Word) :=
  byOrder (addresses a (axes a m (2*g))) fun z =>
    (⟨reduceAt ℓ x (t z) B.degree,
      reductionWork B.degree (dimCount a (axes a m (2*g))) (2^axisCount m (2*g))⟩ : Run _)

theorem cacheBases_val {m : ℕ} (ℓ : ℕ) (x : ZMod ℓ)
    (t : Address a (axes a m (2*g)) → Word) :
    (cacheBases B (m := m) (g := g) ℓ x t).val =
      fun z => reduceAt ℓ x (t z) B.degree := by
  rw [cacheBases,byOrder_val]

@[noinline] def bases (t : Coset m₀ (2*g) → Fin (d₀+1) → Address a (axes a m₀ (2*g)) → Word)
    (i : Fin (d₀+1)) (r : Coset m₀ (2*g)) (ℓ : ℕ) (x : ZMod ℓ) :=
  fun z => reduceAt ℓ x (t r i z) B.degree

theorem bases_eq (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a)
    (hx : Correct B M (load B M a u rows).val V C) (hn : 0 < N₀) (hd : d₀+1 < B.q)
    (i : Fin (d₀+1)) (r : Coset m₀ (2*g)) (ℓ : ℕ) (x : ZMod ℓ) :
    bases B d₀ w j q (a := a) (compile B N₀ M s d₀ hb w j ha h q A u rows).val i r ℓ x =
    localBases B w j (forms n ha h) q L₀ (allLevel A m₀) hb s V C M
      (unitOf B N₀ (eta B d₀ i) (eta_ne B hd i)) r x := by
  funext z
  rw [bases]
  rw [reduceAt_eq,← decode,compile_eq B N₀ M s d₀ hb w j ha h q A u rows V C hx hn hd]
  rfl

end ECSolve.ShortBox.Teich.RAM
