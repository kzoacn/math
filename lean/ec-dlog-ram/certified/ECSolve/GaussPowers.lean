import ECSolve.GaussCounts
import ECSolve.ScalarPPhase

/-!
# Bounds for nested loops with variable rank

A bound on a single power controls products, fixed powers, and the
extra factor coming from the distinguished coordinate. The work
precision depends on logarithms of the side lengths and of the modulus.
-/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.Scalar

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {σ : J → I}
  {d r f g : I → ℕ}

def Power (X : I → Tree) (d f : I → ℕ) : Prop :=
  Small X (fun i => (f i+2)^(d i+1))

namespace Power

theorem pull (h : Power X d f) (e : BinaryPT.Sub X Y σ) :
    Power Y (fun j => d (σ j)) (fun j => f (σ j)) := Small.pull h e

theorem mono (h : Power X d f) (le : ∀ i, g i ≤ f i) : Power X d g :=
  Small.mono h fun i => Nat.pow_le_pow_left (Nat.add_le_add_right (le i) _) _

theorem lower (h : Power X d f) (le : ∀ i, r i ≤ d i) : Power X r f :=
  Small.mono h fun i => Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (le i))

theorem small (h : Power X d f) : Small X f :=
  Small.mono h fun i => (Nat.le_add_right _ _).trans
    (le_self_pow₀ (by omega) (Nat.succ_ne_zero _))

theorem raw (h : Power X d f) : Small X (fun i => (f i)^(d i+1)) :=
  Small.mono h fun _ => Nat.pow_le_pow_left (Nat.le_add_right _ _) _

theorem const (h : Power X d f) (k : ℕ) : Power X d (fun _ => k) := by
  apply (Small.pow h (k+2)).mono
  intro i
  rw [← pow_mul,Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left
    ((Nat.lt_two_pow_self (n:=k+2)).le.trans (Nat.pow_le_pow_left (by omega) _)) _

theorem add (h : Power X d f) (k : Power X d g) :
    Power X d (fun i => f i+g i) := by
  apply (Small.mul h k).mono
  intro i
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem mul (h : Power X d f) (k : Power X d g) :
    Power X d (fun i => f i*g i) := by
  apply (Small.mul h k).mono
  intro i
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem succ (h : Power X d f) : Power X d (fun i => f i+1) := h.add (h.const 1)

theorem later (h : Power X d f) : Power X (fun i => d i+1) f :=
  (Small.mul h (h.small.add (Small.const X 2))).congr fun _ => (pow_succ _ _).symm

theorem pow (h : Power X d f) (k : ℕ) : Power X d (fun i => f i^k) := by
  induction k with
  | zero => simpa using h.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem exp (h : Power X d f) (c : ℕ) : Small X (fun i => f i ^ ((d i+1)*c)) :=
  h.raw.pow_mul_const c

theorem exp_le (h : Power X d f) (c : ℕ) {k : I → ℕ}
    (le : ∀ i, k i ≤ (d i+1)*c) :
    Small X (fun i => (f i+2)^(k i)) :=
  (Small.pow_mul_const h c).mono fun i => Nat.pow_le_pow_right (by omega) (le i)

end Power

def core (D L M T : ℕ) := D + Nat.clog 2 (L+2) + Nat.clog 2 (M+2) + T

def ceiling (a : ℕ) := 100*(1+(a+1)+1+(a+1)*(a+(a+2)+a+2+(a+3)))

theorem working_le {r D L M T b : ℕ} {S : Phase r}
    (hf : S.Fits D L M) (hb : b ≤ T) : working S b ≤ ceiling (core D L M T) := by
  let l := Nat.clog 2 (L+2)
  let m := Nat.clog 2 (M+2)
  let a := core D L M T
  have hd : r ≤ D := hf.dim
  have hr : r ≤ a := by unfold a core; omega
  have hsum : ∑ i, S.len i ≤ D*L := by
    apply (Finset.sum_le_sum fun i _ => hf.len i).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hd
  have hB : sideBound S+2 ≤ (L+2)*(D+2) := by
    unfold sideBound
    nlinarith
  have hl : L+2 ≤ 2^a := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold a core;omega))
  have hM : S.m+2 ≤ 2^a := (Nat.add_le_add_right hf.modulus 2).trans
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (by unfold a core;omega)))
  have hD : D+2 ≤ 2^(a+2) := (Nat.lt_two_pow_self (n:=D+2)).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold a core;omega))
  have hr' : r+1+2 ≤ 2^(a+3) := (show r+1+2 ≤ a+3 by omega).trans Nat.lt_two_pow_self.le
  have hg : Nat.clog 2 ((sideBound S+2)*(S.m+2)*(1+2)*(r+1+2)) ≤ a+(a+2)+a+2+(a+3) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_add _ (_+a) 2,pow_add _ (a+_) a,pow_add _ a (a+2)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (hB.trans (Nat.mul_le_mul hl hD)) hM) (by decide)) hr'
  unfold working ceiling
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (by unfold core; omega) (Nat.mul_le_mul (Nat.succ_le_succ hr) hg))

theorem Power.ceiling (h : Power X d f) : Power X d (fun i => Program.ceiling (f i)) := by
  have ha := ((h.const 1).add h.succ).succ
  have hb := (((h.add (h.add (h.const 2))).add h).add (h.const 2)).add (h.add (h.const 3))
  exact (h.const 100).mul (ha.add (h.succ.mul hb))

structure Scale (X : I → Tree) (d a : I → ℕ) : Prop where
  rank : Power X d d
  work : Power X d a

namespace Scale
variable {a : I → ℕ}

theorem pull (h : Scale X d a) (s : BinaryPT.Sub X Y σ) :
    Scale Y (fun j => d (σ j)) (fun j => a (σ j)) := ⟨h.rank.pull s,h.work.pull s⟩

theorem rank_small (h : Scale X d a) : Small X d := h.rank.small

theorem work_small (h : Scale X d a) : Small X a := h.work.small

theorem determinant (h : Scale X d a) :
    Small X (fun i => ((d i + 1) + 2)^((d i + 1) + 1)) := h.rank.succ.later

theorem plans (h : Scale X d a) : Small X (fun i => planBound (d i+1) (a i)) :=
  ((h.work.const 1).add ((h.work.const 4).mul h.work)).raw

theorem rectangles (h : Scale X d a) : Small X (fun i => rectangleBound (d i+1)) :=
  (h.work.const 2).raw.pow_const_mul 91

theorem candidates (h : Scale X d a) :
    Small X (fun i => (91 * (d i+1)+1)^((d i+1)*2)) :=
  (((h.rank.const 91).mul h.rank.succ).succ).exp 2

theorem nodes (h : Scale X d a) : Small X (fun i => nodeBound (d i+1) (a i)) :=
  ((h.work.const (2^15)).mul h.work.succ).raw

theorem reduction (h : Scale X d a) : Small X (fun i => reductionBound (d i+1) (a i)) :=
  (((Small.const X 4).mul h.work.small).succ).mul
    (((h.rank.const 32).mul h.rank.succ.succ).raw)

theorem sites (h : Scale X d a) : Small X (fun i => siteBound (d i+1) (a i)) :=
  h.plans.mul (h.rectangles.mul h.nodes)

theorem grid (h : Scale X d a) : Small X (fun i => gridSize (d i+1) (a i)) :=
  (((h.work.const (2^23)).mul h.work).succ).exp 2

theorem total (h : Scale X d a) : Small X (fun i => countBound (d i+1) (a i)) :=
  ((h.plans.mul h.reduction).add h.sites).add (h.sites.mul h.grid)

end Scale

theorem scale_of_fits {D L M T b : I → ℕ} {S : ∀ i, Phase (d i)}
    (ha : Power X D (fun i => core (D i) (L i) (M i) (T i)))
    (hf : ∀ i, (S i).Fits (D i) (L i) (M i)) (hb : ∀ i, b i ≤ T i) :
    Scale X d (fun i => working (S i) (b i)) := by
  have h := ha.lower (r:=d) fun i => (hf i).dim
  refine ⟨h.mono (fun i => (hf i).dim.trans ?_),h.ceiling.mono fun i => working_le (hf i) (hb i)⟩
  unfold core
  omega

end ECSolve.Gauss.Program
