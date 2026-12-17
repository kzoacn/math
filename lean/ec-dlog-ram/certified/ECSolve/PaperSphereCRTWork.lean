import ECSolve.PaperSphereCRTNode
namespace ECSolve.FineDigits.SphereCRT
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {A g m Y d a : ℕ}

open TraceRead

/-- Integer RAM charges, exclusive of the supplied sample oracle. Prime
selection uses trial division up to the scan bound. The cache contains
one row per prime, indexed by nonzero arguments. The scan charge includes
the list-to-set pass and all cache membership tests. -/
def scanWork (s : ℕ) := 128*(s+1)^3

/-- Per output coefficient, two CRT digit passes (weighted sum and carry)
and one modulus product. Each digit uses one omitted-factor product, one
modular inverse, and a row of modular powers of exponents below s. -/
def coeffWork (s : ℕ) := 256*(s+1)^3

/-- Allow for prime selection and cache initialization even if recomputed
for each coefficient by the caller. -/
def arithmetic (d s : ℕ) := (d+1)*(scanWork s+coeffWork s+8)

/-- The input level and coordinate layout are shared tables. Count the
weight scan, traversals of the free levels, valuation by bounded power
tests, exponent and size formation, and the final binary logarithm. -/
def prepare (u : ℕ) := 1024*(u+1)^5

def inputSize (n a A m D g r p b e t : ℕ) :=
  n+a+A+m+D+g+r+p+b+e+t+cutoff A m

variable (B : Presentation) (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (R a D : ℕ)

def nodeWork :=
  let N := Free.mass l (2*g) (levels L r)
  let n := Sphere.alphabet R a
  let e := exponentLimit n a A m D g
  let t := Nat.clog 2 (SphereOuter.size B w j r L l R a D)
  let d := e*(B.degree-1)
  prepare (inputSize n a A m D g B.degree B.p.log2 N.log2 e t) +
    arithmetic d (Scalar.scanLimit d t)

def work (A R a D : ℕ) := nodeWork B w j r L (allLevel A m) R a D

/-- Coefficients materialized as a vector using a single sample cache. -/
@[noinline] def build (d H : ℕ) (v : ∀ ℓ, ZMod ℓ → ZMod ℓ) :=
  let t := cache d H v
  let s := Scalar.primes d H
  Vector.ofFn fun i : Fin (d+1) =>
    Scalar.reconstruct s (fun ℓ => lookup d H t ℓ i.val)

def fetch (d H : ℕ) (v : ∀ ℓ, ZMod ℓ → ZMod ℓ) : ℕ → ℤ :=
  let b := build d H v
  fun i => if h : i < d+1 then b[i] else 0

theorem fetch_eq (d H : ℕ) (v : ∀ ℓ, ZMod ℓ → ZMod ℓ) : fetch d H v = compute d H v := by
  funext i
  by_cases hi : i ≤ d
  · simp [fetch,compute,hi,build]
  · simp [fetch,compute,hi]

variable (lo hi J M : ℕ)
    (bases : Coset m (2*g) → ∀ ℓ, ZMod ℓ → SlotsFor a m g → ZMod ℓ)

def run : Run (ℕ → ℤ) :=
  let z := Nat.clog 2 (SphereOuter.size B w j r L l R a D)
  let d := auxDegree B (Sphere.alphabet R a) a A m D g
  let v := SphereOuter.sample w j r L l R lo hi J M D bases
  let x := build d z v
  ⟨fun i => if h : i < d+1 then x[i] else 0, nodeWork B w j r L l R a D⟩

theorem run_val :
    (run B w j r L l R a D lo hi J M bases).val =
      node B w j r L l R lo hi J M D bases := by
  unfold node
  rw [← fetch_eq]
  rfl

end ECSolve.FineDigits.SphereCRT
