import ECSolve.PaperSphereIsolation

namespace ECSolve.FineDigits.Sphere
open ECIdentity.Digits Finset
variable {a B : ℕ}

def radius (B a : ℕ) := a*(B/2)^2
def alphabet (B a : ℕ) := 2*radius B a+1
def centered (B : ℕ) (z : Word (alphabet B a) a) (i : Fin a) : ℤ :=
  (z i).val - (radius B a:ℤ)
def index (B : ℕ) (z : Word (alphabet B a) a) :=
  value B (fun i => centered B z i + (B/2:ℕ))

theorem centered_inj : Function.Injective (centered (a:=a) B) := by
  intro x y h
  funext i
  apply Fin.ext
  have := congrFun h i
  unfold centered at this
  omega

theorem index_eq {x y : Word (alphabet B a) a} (h : index B x = index B y) :
    value B (centered B x) = value B (centered B y) := by
  simpa only [index,value,add_mul,sum_add_distrib,add_left_inj] using h

theorem representative (hB : Odd B) {u : ℕ} (hu : u < B^a) :
    ∃ z : Word (alphabet B a) a, index B z = u ∧ balanced B (centered B z) ∧
      energy (centered B z) ≤ radius B a := by
  let w := digits B a u hu
  let x := fun i => ((w i).val:ℤ) - (B/2:ℕ)
  have hh (i) : |x i| ≤ (B/2:ℕ) := by
    have := (w i).isLt
    obtain ⟨t,ht⟩ := hB
    unfold x
    rw [abs_le]
    omega
  have hr (i : Fin a) : B/2 ≤ radius B a := by
    unfold radius
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt))
  let z : Word (alphabet B a) a := fun i =>
    ⟨(x i + radius B a).toNat, by have hi := abs_le.mp (hh i); have := hr i; unfold alphabet; omega⟩
  have hz : centered B z = x := by
    funext i
    have hi := abs_le.mp (hh i)
    have := hh i
    have := hr i
    simp only [centered,z]
    omega
  refine ⟨z,?_,?_,?_⟩
  · rw [index,hz]
    simp only [x,sub_add_cancel,value]
    have hw : ∑ i, (w i).val * B^i.val = u := (number_sum w).symm.trans (number_digits hu)
    exact_mod_cast hw
  · rw [hz]
    intro i
    have hi := abs_le.mp (hh i)
    have := hh i
    obtain ⟨t,ht⟩ := hB
    omega
  · rw [hz,energy]
    refine (sum_le_sum (s := univ) (g := fun _ => ((B/2:ℕ):ℤ)^2)
      (fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh i) _)).trans ?_
    simp [radius]

def shell (B a lo hi J : ℕ) :=
  univ.filter fun z : Word (alphabet B a) a =>
    lo ≤ index B z ∧ index B z < hi ∧ energy (centered B z) = J

variable {K : Type*} [AddCommMonoid K] (f : ℕ → K)
def total (B a lo hi J : ℕ) :=
  ∑ z ∈ shell B a lo hi J, f (index B z).toNat

theorem detects (hB : Odd B) {lo hi : ℕ} (hc : hi ≤ B^a)
    (unique : ∀ i ∈ Ico lo hi, f i ≠ 0 → ∀ j ∈ Ico lo hi, f j ≠ 0 → i = j) :
    (∃ J ≤ radius B a, total f B a lo hi J ≠ 0) ↔ ∃ i ∈ Ico lo hi, f i ≠ 0 := by
  constructor
  · rintro ⟨J,_,h⟩
    by_contra! hn
    apply h
    apply sum_eq_zero
    intro z hz
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp hz
    exact hn _ (mem_Ico.mpr (by omega))
  · rintro ⟨i,hi',hf⟩
    obtain ⟨z,hz,hbal,he⟩ := representative hB ((mem_Ico.mp hi').2.trans_le hc)
    let J := (energy (centered B z)).toNat
    have hj : energy (centered B z) = J :=
      (Int.toNat_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hm : z ∈ shell B a lo hi J := by
      have := mem_Ico.mp hi'
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    refine ⟨J,by omega,?_⟩
    rw [total,sum_eq_single_of_mem z hm,hz,Int.toNat_natCast]
    · exact hf
    intro y hy hne
    obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hy
    by_contra h
    have hyi := unique i hi' hf (index B y).toNat (mem_Ico.mpr (by omega)) h
    exact hne (centered_inj (isolated hB.pos _ _ hbal
      (index_eq (by omega)) (by omega)).symm)

end ECSolve.FineDigits.Sphere
