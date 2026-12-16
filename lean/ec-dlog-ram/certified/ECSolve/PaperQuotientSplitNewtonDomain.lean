import ECSolve.PaperQuotientSplitNewtonMask

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits
open scoped Classical
variable {A M g m D Y d n a ℓ : ℕ} (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (S : Finset (Word n a))
    (σ : Fin (Edge.quotientCount w j.val) → Bool) (c : Coset m (2*g))

def domain (A D : ℕ) : Finset (Variables a m (2*g)) :=
  S.image Joint.digitsVec ×ˢ
    ((points r L A D).filter (fun p => Newton.Formula.residue p = c)).image high

theorem mem_domain (v : Variables a m (2*g)) :
    v ∈ domain w j r L S c A D ↔
      v.1 ∈ S.image Joint.digitsVec ∧ inflate c v.2 ∈ points r L A D := by
  rw [domain,mem_product]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    rw [← he,← (mem_filter.mp hp).2,inflate_high]
    exact (mem_filter.mp hp).1
  exact fun h => mem_image.mpr ⟨_,mem_filter.mpr ⟨h,residue_inflate c _⟩,high_inflate c _⟩

theorem coord_bound {v : Variables a m (2*g)} (hv : v ∈ domain w j r L S c A D)
    (i : Fin (axes a m (2*g))) :
    ((equiv a m (2*g)).symm v i).natAbs ≤ limit n A m D := by
  rcases v with ⟨u,p⟩
  obtain ⟨hu,hp⟩ := (mem_domain w j r L S c _).mp hv
  obtain ⟨z,_,he⟩ := mem_image.mp hu
  change Joint.digitsVec z = u at he
  subst u
  have hx := assignment_bound z (inflate c p) (le_max_left n _)
    (fun t => (Free.coord_bound hp t).trans (le_max_right _ _)) i
  rw [assignment,high_inflate] at hx
  exact hx

theorem digits_inj : Function.Injective (Joint.digitsVec (B:=n) (d:=a)) := by
  intro u v he
  funext i
  exact Fin.ext (by simpa [Joint.digitsVec] using congrFun he i)

def sumOver (M D : ℕ) (b : SlotsFor a m g → ZMod ℓ) :=
  ∑ v ∈ domain w j r L S c A D,
    if Grid.accept (windows (g:=g) w j (m:=m) A M D) (read w j r L σ c A M v)
      then (Grid.coeff l (inflate c v.2):ZMod ℓ) *
        ∏ i, b i ^ (exponents (limit n A m D) v i).toNat
      else 0

theorem sumOver_eq (M D : ℕ) (b : SlotsFor a m g → ZMod ℓ) (ha : 0 < A) :
    sumOver w j r L l S σ c M D b =
      ∑ p ∈ points r L A D with Newton.Formula.residue p = c ∧ allowed w j r L A M p σ,
        (Grid.coeff l p:ZMod ℓ) * ∑ z ∈ S, wave A D b p z := by
  rw [sumOver,domain,sum_product,sum_image digits_inj.injOn,sum_comm]
  have hh : Set.InjOn high ↑((points r L A D).filter (fun p => Newton.Formula.residue p = c)) :=
    (high_inj c).mono (fun p hp => (mem_filter.mp hp).2)
  rw [sum_image hh,← filter_filter]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp₀,rfl⟩ := mem_filter.mp hp
  rw [mul_sum,← sum_const_zero (s:=S) (M:=ZMod ℓ),← sum_ite_irrel]
  refine sum_congr rfl fun z _ => ?_
  have h := allowed_iff w j r L σ (Newton.Formula.residue p) M
    (Joint.digitsVec z,high p) ha (D:=D) (by simpa using hp₀)
  simp only [inflate_high] at h
  simp only [inflate_high,← h]
  split
  · congr 1
    refine prod_congr rfl fun i _ => ?_
    have hx := assignment_bound z p (le_max_left n _)
      (fun t => (Free.coord_bound hp₀ t).trans (le_max_right _ _))
    exact congrArg (b i ^ ·) (exponent_eq hx i.2).2
  · simp


theorem exponents_pos {v : Variables a m (2*g)}
    (hv : v ∈ domain w j r L S c A D) (i : SlotsFor a m g) :
    0 < exponents (limit n A m D) v i :=
  (exponent_eq (coord_bound w j r L S c hv) i.2).1

theorem separated_domain (M D : ℕ) (b : SlotsFor a m g → ZMod ℓ) (ha : 0 < A) :
    separatedNode w j r L l S M D c b =
      if admissible w j r L A c ∧ ∀ i, b i ≠ 0 then
        ∑ σ ∈ choices w j r, (∏ i, polarity (σ i) : ℤ) * sumOver w j r L l S σ c M D b
      else 0 := by
  simp only [separatedNode, sumOver_eq w j r L l S _ c M D b ha]

theorem filtered_count (hY : Odd Y) (M D : ℕ) :
    Fintype.card (Fin (Edge.quotientCount w j.val)) ≤ d ∧
    ∀ i, (windows (g:=g) w j (m:=m) A M D i).len ≤
      testWidth (A^2+1) M Y g (span A m g D)+1 := by
  constructor
  · rw [Fintype.card_fin]
    exact (Edge.counts j.isLt).2.1
  intro i
  have H := Nat.mul_le_mul_right (span A m g D+1) (Expand.mult_bounds hY j i).2.1
  unfold windows testWidth
  dsimp only
  omega

end ECSolve.FineDigits.Signed.Compress
