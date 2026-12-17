import ECSolve.PaperSpherePrefix
import ECSolve.PaperWindowExecutable
import ECSolve.PaperGridWindow
import ECSolve.PaperQuotientSplitNewtonDomain

noncomputable section
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Digits Primary ShortBox Lifted Grid Finset Windows Signed.Compress
open Newton.Formula (Coset)
open scoped Classical
variable {A m g k V B a lo hi J : ℕ}

def center (B : ℕ) (x : Fin a → ℤ) (i : Fin a) := x i - (Sphere.radius B a:ℤ)
def idx (B : ℕ) (x : Fin a → ℤ) := Sphere.value B (fun i => center B x i + (B/2:ℕ))
def norm (B : ℕ) (x : Fin a → ℤ) := (Sphere.energy (center B x)).toNat

theorem shell_iff (hJ : J ≤ Sphere.radius B a) (x : Fin a → ℤ) :
    x ∈ (Sphere.shell B a lo hi J).image Joint.digitsVec ↔
      norm B x = J ∧ (lo:ℤ) ≤ idx B x ∧ idx B x < hi := by
  have hn : 0 ≤ Sphere.energy (center B x) := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hz
    exact ⟨congrArg Int.toNat h₃ |>.trans (Int.toNat_natCast _),h₁,h₂⟩
  rintro ⟨he,h₁,h₂⟩
  have hh : Sphere.energy (center B x) = J := by unfold norm at he; omega
  have h (i : Fin a) : 0 ≤ x i ∧ x i < Sphere.alphabet B a := by
    have hs : (center B x i)^2 ≤ Sphere.energy (center B x) :=
      single_le_sum (f := fun j => (center B x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have ht := Int.natAbs_le_self_sq (center B x i)
    rw [hh] at hs
    unfold center at hs ht
    unfold Sphere.alphabet
    omega
  let z : Word (Sphere.alphabet B a) a := fun i => ⟨(x i).toNat,by have := h i; omega⟩
  have hz : Joint.digitsVec z = x := funext fun i => Int.toNat_of_nonneg (h i).1
  refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,hz⟩
  rw [← hz] at h₁ h₂ hh
  exact ⟨h₁,h₂,hh⟩

def space (A V B a lo hi J : ℕ) (c : Coset m g) (d : Fin m → ℕ) :=
  (Sphere.shell B a lo hi J).image Joint.digitsVec ×ˢ
    ((Free.space A V g d).filter (fun p => Newton.Formula.residue p = c)).image Newton.Formula.high

theorem mem_space (c : Coset m g) (d : Fin m → ℕ) (hJ : J ≤ Sphere.radius B a)
    (v : Variables a m g) :
    v ∈ space A V B a lo hi J c d ↔
      (norm B v.1 = J ∧ (lo:ℤ) ≤ idx B v.1 ∧ idx B v.1 < hi) ∧
        inflate c v.2 ∈ Free.space A V g d := by
  rw [space,mem_product,shell_iff hJ]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    rw [← he,← (mem_filter.mp hp).2,inflate_high]
    exact (mem_filter.mp hp).1
  exact fun h => mem_image.mpr ⟨_,mem_filter.mpr ⟨h,residue_inflate c _⟩,high_inflate c _⟩

def prepend (lo hi : ℕ) (h : lo < hi) (w : Fin k → Interval) : Fin (k+1) → Interval :=
  Fin.cons ⟨lo,hi-lo,by omega⟩ w

def augment (B : ℕ) (x : Variables a m g → Fin k → ℤ) (v : Variables a m g) : Fin (k+1) → ℤ :=
  Fin.cons (idx B v.1) (x v)

theorem accept_iff (B : ℕ) (h : lo < hi) (w : Fin k → Interval)
    (x : Variables a m g → Fin k → ℤ) (v : Variables a m g) :
    accept (prepend lo hi h w) (augment B x v) ↔
      ((lo:ℤ) ≤ idx B v.1 ∧ idx B v.1 < hi) ∧ accept w (x v) := by
  unfold accept
  rw [Fin.forall_fin_succ]
  simp only [prepend,augment,Fin.cons_zero,Fin.cons_succ]
  rw [Nat.cast_sub h.le,add_sub_cancel]

variable (l : Weights A m)
def scales (V J g : ℕ) : Fin (g+2) → Damping.Axis :=
  Fin.cons ⟨J+1,by omega,fun j => if j = J then 1 else 0⟩ (Grid.axes l V g)

def norms (B : ℕ) (c : Coset m g) (v : Variables a m g) : Fin (g+2) → ℕ :=
  Fin.cons (norm B v.1) (Grid.norms (inflate c v.2))

theorem target (V J B : ℕ) (c : Coset m g) (d : Fin m → ℕ) (v : Variables a m g) :
    Damping.value (scales l V J g) (norms B c v) =
      if norm B v.1 = J ∧ inflate c v.2 ∈ Free.space A V g d then
        (factorAt l (inflate c v.2):ℂ) else 0 := by
  have ht := targets (V:=V) l d (inflate c v.2)
  rw [Damping.value,Fin.prod_univ_succ]
  unfold Damping.value at ht
  simp only [scales,norms,Fin.cons_succ,Fin.cons_zero,ht]
  simp only [Damping.Axis.target]
  split_ifs <;> first | solve | simp | omega | tauto


theorem damped (c : Coset m g) (d : Fin m → ℕ) (hJ : J ≤ Sphere.radius B a)
    (h : lo < hi) (w : Fin k → Interval) (x : Variables a m g → Fin k → ℤ)
    (u : Variables a m g → ℂ) :
    Damping.exactSum (scales l V J g) (norms B c) (Damping.masked u (prepend lo hi h w) (augment B x)) =
      ∑ v ∈ space A V B a lo hi J c d, if accept w (x v) then
        (factorAt l (inflate c v.2):ℂ) * u v else 0 := by
  unfold Damping.exactSum
  rw [tsum_eq_sum (s := space A V B a lo hi J c d)]
  · refine sum_congr rfl fun v hv => ?_
    obtain ⟨⟨he,hidx⟩,hp⟩ := (mem_space c d hJ _).mp hv
    rw [target _ _ _ _ _ d,Damping.masked,accept_eq,ite_eq_left (And.intro he hp)]
    simp only [accept_iff, hidx,true_and]
    split <;> ring
  intro v hv
  rw [mem_space c d hJ] at hv
  rw [target _ _ _ _ _ d,Damping.masked,accept_eq]
  simp only [accept_iff]
  split_ifs <;> first | solve | simp | tauto

end ECSolve.FineDigits.SphereGrid
