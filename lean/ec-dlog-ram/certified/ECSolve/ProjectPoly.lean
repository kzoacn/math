import ECSolve.ProjectMoment

/-!
# Simultaneous specialization along all Boolean branches

It suffices to check the weighted sum on arbitrary ordinate monomials.
The product of the independent moments handles the constant expression.
A polynomial expression of height d acts on every such test by raising
the degree bound by at most d, including when it is a product.
-/

noncomputable section
namespace ECSolve.Project
open Finset PowerSeries

variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def monomial {A : Type*} [CommMonoid A] (α : ι → ℕ) (z : ι → A) := ∏ i, z i ^ α i

def bump (α : ι → ℕ) (i : ι) := fun j => (if j = i then 1 else 0) + α j

theorem sum_bump (α : ι → ℕ) (i : ι) : ∑ j, bump α i j = 1 + ∑ j, α j := by
  simp only [bump, sum_add_distrib, Fintype.sum_ite_eq' i (fun _ => 1)]

theorem monomial_bump {A : Type*} [CommMonoid A] (α : ι → ℕ) (i : ι) (z : ι → A) :
    monomial (bump α i) z = z i * monomial α z := by
  simp only [monomial,bump,pow_add,pow_ite,pow_one,pow_zero,
    prod_mul_distrib,Fintype.prod_ite_eq']

variable (y₀ : ι → K) (Y : ι → Bool → K⟦X⟧)

def Good (d : ℕ) (f : Ring ι K) : Prop :=
  ∀ α : ι → ℕ, Represents (d + 2 * ∑ i, α i)
    (∑ ε, weight y₀ Y ε * (f.2 ε * monomial α (fun i => Y i (ε i))))
    (f.1 * monomial α y₀)

variable {y₀ Y} {d e : ℕ} {f g : Ring ι K} {L N : ι → Polynomial K}

theorem Valid.good_one (h : Valid y₀ Y L N) : Good y₀ Y 0 1 := by
  intro α
  have hm := Represents.prod (s := univ)
    (c := fun i => 2 * α i) (f := fun i => moment y₀ Y i (α i))
    (g := fun i => y₀ i ^ α i) (fun i _ => h.moment_represents i (α i))
  unfold moment at hm
  rw [Fintype.prod_sum] at hm
  simp only [prod_mul_distrib, ← mul_sum] at hm
  simpa only [Nat.zero_add,Prod.fst_one,Prod.snd_one,Pi.one_apply,one_mul,weight,monomial] using hm

namespace Good

theorem mono (hf : Good y₀ Y d f) (he : d ≤ e) : Good y₀ Y e f :=
  fun α => (hf α).mono (Nat.add_le_add_right he _)

theorem add (hf : Good y₀ Y d f) (hg : Good y₀ Y d g) : Good y₀ Y d (f+g) := by
  intro α
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  exact (hf α).add (hg α)

theorem neg (hf : Good y₀ Y d f) : Good y₀ Y d (-f) := by
  intro α
  simp only [Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,neg_mul,mul_neg,sum_neg_distrib]
  exact (hf α).neg

theorem scale {x : K⟦X⟧} {a : K} (hx : Represents e x a) (hf : Good y₀ Y d f) :
    Good y₀ Y (e+d) ((a,fun _ => x) * f) := by
  intro α
  have h := hx.mul (hf α)
  rw [← Nat.add_assoc,mul_sum _ _ x] at h
  simpa only [Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,mul_assoc,mul_comm,mul_left_comm] using h

theorem ord (i : ι) (hf : Good y₀ Y d f) :
    Good y₀ Y (2+d) ((vars y₀ Y).y i * f) := by
  intro α
  have h := hf (bump α i)
  rw [sum_bump, show d + 2 * (1 + ∑ j, α j) = 2 + d + 2 * ∑ j, α j by omega] at h
  simpa only [vars,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,monomial_bump,
    mul_assoc,mul_comm,mul_left_comm] using h

theorem act (hf : Height.Poly (vars y₀ Y) d f) :
    ∀ {e : ℕ} {g : Ring ι K}, Good y₀ Y e g → Good y₀ Y (d+e) (f*g) := by
  induction hf with
  | const x => exact fun hg => scale (Represents.const x) hg
  | param => exact fun hg => scale Represents.param hg
  | ord i => exact fun hg => ord i hg
  | add _ _ ih ik =>
    intro e g hg
    rw [add_mul]
    exact (ih hg).add (ik hg)
  | neg _ ih =>
    intro e g hg
    rw [neg_mul]
    exact (ih hg).neg
  | mul _ _ ih ik =>
    intro e g hg
    rw [mul_assoc,Nat.add_assoc]
    exact ih (ik hg)
  | mono _ h ih => exact fun hg => (ih hg).mono (Nat.add_le_add_right h _)

end Good

theorem Valid.good (h : Valid y₀ Y L N) (hf : Height.Poly (vars y₀ Y) d f) :
    Good y₀ Y d f := by
  simpa only [Nat.add_zero,mul_one] using Good.act hf h.good_one

theorem Valid.project (h : Valid y₀ Y L N) (hf : Height.Poly (vars y₀ Y) d f) :
    ∃ P : Polynomial K, P.natDegree ≤ d ∧
      (∑ ε, weight y₀ Y ε * f.2 ε) = (P : K⟦X⟧) ∧ P.eval 1 = f.1 := by
  change Represents d (∑ ε, weight y₀ Y ε * f.2 ε) f.1
  simpa [monomial] using h.good hf (fun _ => 0)

end ECSolve.Project
