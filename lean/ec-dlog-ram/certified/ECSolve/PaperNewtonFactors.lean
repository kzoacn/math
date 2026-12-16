import ECSolve.PaperTeichCRT

noncomputable section
namespace ECSolve.FineDigits.Newton
open ECIdentity Joint Finset
variable {K : Type*} {ι : Type} [Field K] [Fintype ι] {n a : ℕ}

abbrev Row (ι : Type*) (a : ℕ) := Option (Option (Tag ι a))
abbrev Slot (ι : Type*) (a n : ℕ) := Row ι a × Index n × Bool

def power (L : ℕ) (x : Fin n → ℤ) (i : Index n × Bool) :=
  if i.2 then (basis x i.1 + ↑(L^2+2:ℕ)).toNat else L^2+2

theorem power_bound {x : Fin n → ℤ} {L : ℕ} (hx : ∀ i, (x i).natAbs ≤ L)
    (i : Index n × Bool) : 0 < power L x i ∧ power L x i ≤ 2*(L^2+2) := by
  have := basis_bound hx i.1
  unfold power
  split <;> omega

theorem mass {x : Fin n → ℤ} {L : ℕ} (hx : ∀ i, (x i).natAbs ≤ L) :
    ∑ i : Slot ι a n, power L x i.2 ≤ Fintype.card (Slot ι a n) * (2*(L^2+2)) := by
  simpa using (sum_le_sum (s := (univ : Finset (Slot ι a n))) fun i _ => (power_bound hx i.2).2)

def pair (f g : Index n → K) (i : Index n × Bool) := if i.2 then f i.1 else g i.1

theorem pair_prod (L : ℕ) (x : Fin n → ℤ) (f g : Index n → K) :
    ∏ i, pair f g i ^ power L x i = scalar (L^2+2) f g x := by
  simp [Fintype.prod_prod_type,pair,power,scalar]

variable (A : Bases (PowerSeries K) ι a) (V : (PowerSeries K)ˣ)
  (r M : ℕ) (u : (Fin n → ℤ) → ℤ) (e : Tag ι a → (Fin n → ℤ) → ℤ)

def factors (z : K) (i : Slot ι a n) : K :=
  match i.1 with
  | none => pair (fun j => z^((r:ℤ)*coeff u j)) (fun j => (z^((r:ℤ)*coeff u j))⁻¹) i.2
  | some none => pair (base z M V u) (dual z M V u) i.2
  | some (some j) => pair (base z M (bases A j) (e j)) (dual z M (bases A j) (e j)) i.2

theorem factors_eq (L : ℕ) (z : K) (x : Fin n → ℤ) :
    ∏ i, factors A V r M u e z i ^ power L x i.2 = node A V r M L u e z x := by
  rw [Fintype.prod_prod_type,Fintype.prod_option,Fintype.prod_option]
  simp only [factors,pair_prod,node,mul_assoc]


open ShortBox ShortBox.Lifted ShortBox.Lifted.Grid

def limit (ι : Type*) [Fintype ι] (a n L : ℕ) :=
  Fintype.card (Slot ι a n) * (2*(L^2+2))

variable (B : Primary.Presentation) {m g H W t : ℕ}

theorem node_grid (T : Bases (PowerSeries B.K) ι a) (U : (PowerSeries B.K)ˣ)
    (L : ℕ) (z : B.K)
    (l : Level t m) (d : Fin m → ℕ) (hd : ∀ i, d i ≤ g)
    (S : Finset (Vec m)) (sign : Vec m → ℤ) (f : Vec m → B.K)
    (hs : ∀ x, sign x ≠ 0 → f x ≠ 0 → x ∈ S)
    (hc : ∀ x, sign x ≠ 0 → f x ≠ 0 → Covers t H d x)
    (pack : Grid.Point m g → Fin n → ℤ)
    (hx : ∀ y ∈ Free.space t H g d, ∀ j, (pack y j).natAbs ≤ L)
    (hf : ∀ y ∈ Free.space t H g d, sign (output t d y) ≠ 0 →
      node T U r M L u e z (pack y) = f (output t d y))
    (hw : ∀ y ∈ Free.space t H g d, (Grid.coeff l y * sign (output t d y)).natAbs ≤ W)
    (P : Finset ℕ) (v : ∀ ℓ, ZMod ℓ → ZMod ℓ) (ht : ∀ ℓ ∈ P, ℓ.Prime)
    (hb : Teich.bits B (Free.mass l g d) (Free.space t H g d).card W (limit ι a n L) + 4 ≤ P.card)
    (hp : ∀ ℓ ∈ P, limit ι a n L*(B.degree-1) < ℓ)
    (hv : ∀ ℓ ∈ P, ∀ w, v ℓ w = Teich.sample B (Free.mass l g d) (Free.space t H g d)
      (fun y => Grid.coeff l y * sign (output t d y)) (factors T U r M u e z)
        (fun y i => power L (pack y) i.2) w) :
    Teich.recover B (Free.mass l g d) (Teich.interpolate (limit ι a n L*(B.degree-1)) P v) =
      ∑ x ∈ S, (sign x:B.K)*f x := by
  refine Teich.from_samples B (factors T U r M u e z) l d hd S sign f hs hc
    (fun y i => power L (pack y) i.2) ?_ (fun y hy => mass (hx y hy)) hw P v ht hb hp hv
  intro y hy h
  rw [factors_eq,hf y hy h]

end ECSolve.FineDigits.Newton
