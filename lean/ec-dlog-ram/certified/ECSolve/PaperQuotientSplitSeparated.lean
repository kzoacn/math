import ECSolve.PaperQuotientSplitBranch

namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Finset ShortBox Lifted Grid
variable {R : Type*} [CommRing R] {M A B g m h k D : ℕ} {t : R}

def signs (q : Choice g) : Finset Bool := if q.isSome then univ else {true}

def piece (M B : ℕ) (t : R) (z : Rˣ) (b : ℕ) (q : Choice g) (s : Bool) (p : ℤ × ℤ) :=
  match q with
  | none => full t z b p.1 p.2
  | some j =>
    let i := if s then j.val else j.val+1
    let f := half B M g i p.1 p.2 (mono t z p.1 p.2)
    if s then f else -f

theorem cell_sep (t : R) (z : Rˣ) (b : ℕ) (q : Choice g) (p : ℤ × ℤ) :
    cell B M t z b True q p = ∑ s ∈ signs q, piece M B t z b q s p := by
  cases q <;> simp [signs,piece,cell,band,sub_eq_add_neg]

variable (q : Fin k → Choice g) (u : Fin h → Rˣ) (z : Fin k → Rˣ) (b : Fin k → ℕ)
  (e : Layout (Slots h q) (Fin k) m)

def separated (M B : ℕ) (t : R) (s : Fin k → Bool) (x : Vec m) :=
  (∏ i, th t (join q u z i) (join q (fun _ : Fin h => 1) b i) ((pack e).symm x |>.1 i)) *
    ∏ j, piece M B t (z j) (b j) (q j) (s j) ((pack e).symm x |>.2 j)

theorem separated_sum (l : Level A m)
    (ht : t^(M+1) = 0) (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2) :
    (∑ s ∈ Fintype.piFinset (fun j => signs (q j)),
      ∑ p ∈ Free.space A (radius A m D) (2*g) (levels e q),
        (Grid.coeff l p:R) * separated q u z b e M (A^2+1) t s (output A (levels e q) p)) =
    (Free.mass l (2*g) (levels e q):R) * amplitude q u z b (A^2+1) M t := by
  rw [← amplitude_sum q u z b e l ht ha hb hy hc,Free.flatten,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum]
  congr 1
  unfold lattice separated
  simp only [mem_univ,cell_sep]
  rw [prod_univ_sum (fun j => signs (q j)) (fun j s =>
    piece M (A^2+1) t (z j) (b j) (q j) s ((pack e).symm (output A (levels e q) p) |>.2 j)),mul_sum]

theorem dimension (e : Layout (Slots h q) (Fin k) m) : m ≤ h+3*k := by
  have hc := Fintype.card_congr e
  have hs := Fintype.card_subtype_le (fun i => (q i).isSome)
  simp only [Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hc hs
  omega

theorem sign_count : (Fintype.piFinset fun j => signs (q j)).card ≤ 2^k := by
  simpa using card_le_univ (Fintype.piFinset fun j => signs (q j))

end ECSolve.FineDigits.Signed
