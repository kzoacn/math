import ECSolve.PaperSphereGrid
import ECSolve.PaperWindowExecutableCount

/-! Charge the scalar decoder with an explicit array for repeated phases. -/
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Digits Primary ShortBox Lifted Grid Finset Windows Signed.Compress
open ShortBox.Window
open scoped Classical
variable {A m g Y d a k ℓ : ℕ}

def periods (A m V J g : ℕ) :=
  let f := 8*(g+2)
  f*(J+1) * (f*(V+1) * (f*(cutoff A m+1))^g)

theorem periods_eq (l : Weights A m) (V J g : ℕ) :
    Fintype.card (Damping.Frequency (scales l V J g)) = periods A m V J g := by
  rw [Damping.frequency_count,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp [periods,scales,Grid.axes,Damping.Axis.period]

variable (l : Level A m) (V J B a g q : ℕ)
def precisionBits :=
  Damping.aggregateBits (scales (reduced l q) V J g)
    (targetBits A m V g (Nat.clog 2 q) B a q) (bits A m V J g a) (Nat.clog 2 q)

variable {lo hi : ℕ} (h : lo < hi) (w : Fin k → Interval)

def decodeCalls (h : lo < hi) :=
  ∑ _ : Fin (q-1), ∑ _ : Damping.Frequency (scales (reduced l q) V J g),
    gaussianCalls (prepend lo hi h w) (precisionBits l V J B a g q) (bits A m V J g a)

theorem decodeCalls_eq :
    decodeCalls l V J B a g q w h =
      (q-1) * periods A m V J g *
        gaussianCalls (prepend lo hi h w) (precisionBits l V J B a g q) (bits A m V J g a) := by
  simp only [decodeCalls,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,periods_eq,mul_assoc]

def rank (a m g d e : ℕ) :=
  Window.span (d+d) (treeDepth e) + Newton.Formula.axes a m g

theorem rank_eq (a m g d e : ℕ) :
    rank a m (2*g) (d+1) e =
      a + (4*g+1)*m + (d+1)*(2+8*Nat.clog 2 (e+1)) := by
  unfold rank Window.span treeDepth Newton.Formula.axes
  ring

def cache (T : Scalar.Responses) (q : ℕ) : Scalar.Responses :=
  let phases := Array.ofFn (fun i : Fin (q-1) => T.phase i)
  ⟨T.roots,fun i => phases[i]?.getD (0,0)⟩

theorem cache_eq (T : Scalar.Responses) (z : ZMod q) (r s : ℕ) :
    (cache T q).decode z r s = T.decode z r s := by
  have he : (cache T q).numerator z = T.numerator z := by
    apply sum_congr rfl
    intro i hi
    have hx := mem_range.mp hi
    simp [cache,hx]
  rw [Scalar.Responses.decode,Scalar.Responses.decode,he]

section
open Gaussian.Gram.RatForm Scalar
variable {I : Type} [Fintype I] {g a q : ℕ} (c : Newton.Formula.Coset m g)
    (F : Row (Newton.Formula.axes a m g) k) (Q : Quad (Newton.Formula.axes a m g))
    (b : I → ZMod q)

def sharedCore (lo hi : ℕ) : ZMod q :=
  if h : lo < hi then
    if ∀ i, b i ≠ 0 then
      let r := Nat.clog 2 q
      let s := tableData (V:=V) (q:=q) J B c w F Q l h
      (cache (answers (reduced l q) V J B a r q s) q).decode (generator q)
        (rootBits q 1 (width A m V g r B a)+2) (targetBits A m V g r B a q+3)
    else 0
  else 0

theorem sharedCore_eq :
    sharedCore l V J B w c F Q b lo hi = computeCore J B c w F Q l b V lo hi := by
  simp only [sharedCore,computeCore,evaluate,solve,cache_eq]
end
section
variable {A m g Y d a k ℓ : ℕ} [Fact ℓ.Prime] (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Signed.Choice g)
    (L : Signed.Layout (Signed.Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (σ : Fin (Edge.quotientCount w j.val) → Bool) (c : Newton.Formula.Coset m (2*g))
    (M D B lo hi J : ℕ) (o : Fin k ≃ SlotsFor a m g) (b : SlotsFor a m g → ZMod ℓ)

def shared : ZMod ℓ :=
  sharedCore l (Signed.radius A m D) J B (windows (g:=g) w j (m:=m) A M D) c
    (Signed.Compress.forms w j r L σ c a A M) (Signed.Compress.phase (limit (Sphere.alphabet B a) A m D) o b)
    b lo hi

theorem shared_eq :
    shared w j r L l σ c M D B lo hi J o b = compute w j r L l σ c M D B lo hi J o b := by
  exact sharedCore_eq _ _ _ _ _ _ _ _ _

def sharedCalls :=
  if h : lo < hi then
    if ∀ i, b i ≠ 0 then
      decodeCalls l (Signed.radius A m D) J B a (2*g) ℓ
        (windows (g:=g) w j (m:=m) A M D) h
    else 0
  else 0

end
end ECSolve.FineDigits.SphereGrid
