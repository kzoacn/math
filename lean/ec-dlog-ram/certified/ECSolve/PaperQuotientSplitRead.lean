import ECSolve.PaperQuotientSplitTeich
import ECSolve.PaperConstruct

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Uniqueness ShortBox Teich Lifted Grid Primary Finset Scales
variable (B : Presentation) {A M g h k D : ℕ}

def allLevel (A : ℕ) : (m : ℕ) → Level A m
  | n+1 => Compressed.level A n
  | 0 => ⟨1,by decide,fun _ => 1,by
      intro z
      have hs : Theta.slice z 0 = {(0,0)} := by
        ext u
        rw [Theta.mem_slice,mem_singleton]
        exact iff_of_true ⟨by simp [normSq],Subsingleton.elim _ _⟩ (Subsingleton.elim _ _)
      rw [show cutoff A 0 = 0 by simp [cutoff]]
      rw [Fin.sum_univ_one]
      simp [hs]⟩

def dim (h : ℕ) (q : Fin k → Choice g) :=
  Fintype.card (Slots h q ⊕ (Fin k × Bool))

def layout (h : ℕ) (q : Fin k → Choice g) : Layout (Slots h q) (Fin k) (dim h q) :=
  Fintype.equivFin _

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {a : ℕ}

def readProduct (A M D g : ℕ) (t : PowerSeries B.K) (C : Joint.Bases (PowerSeries B.K) ι a)
    (b : Fin k → ℕ) (v : Fin h → ι → ℤ) (w : Fin k → ι → ℤ) :=
  let CC := Flatten.mapBases (cut B.K M) C
  scale b CC v w *
    ∑ q : Fin k → Choice g, readJet B q
      (fun i => argument (v i) C.U) (fun i => argument (w i) C.U) b
      (layout h q) (allLevel A _) t M D

theorem readProduct_eq {t : PowerSeries B.K} (ht : t.constantCoeff = 0)
    (C : Joint.Bases (PowerSeries B.K) ι a) (b : Fin k → ℕ)
    (v : Fin h → ι → ℤ) (w : Fin k → ι → ℤ)
    (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2) :
    let CC := Flatten.mapBases (cut B.K M) C
    readProduct B A M D g t C b v w =
      scale b CC v w * ∑ q : Fin k → Choice g,
        amplitude q (fun i => argument (v i) CC.U) (fun j => argument (w j) CC.U)
          b (A^2+1) M (cut B.K M t) := by
  intro CC
  unfold readProduct
  dsimp only
  apply congrArg (scale b CC v w * ·)
  refine sum_congr rfl fun q _ => ?_
  rw [readJet_eq _ _ _ _ _ _ _ ht ha hb hy hc]
  congr 1 <;> funext i <;> exact TateAddition.argument_map _ _ _


open Expand Digits
attribute [local instance] Pullback.colOrder
variable {Y d n : ℕ} (T : Family.Data (Col a) B.K)
  (c : Edge.Label a → B.Kˣ) (ε : Degree.Signs a) (word : Word Y d)
  (forms : Pullback.Forms n a) (digits : Word n a)

def branchJet (A M D g : ℕ) :=
  let t := ((T.path ε).main (T.seed ε)).t
  let C := branchBases (T.path ε) (T.seed ε) c
  let CC := Flatten.mapBases (cut B.K M) C
  ∑ l : Fin a, ∑ j : Edge.Step word, ∑ x ∈ box digits l,
    readProduct B A M D g t C (Edge.multiplier word j.val)
      (fun i => ordinaryForm word j.val forms i x)
      (fun i => quotientForm word j.val forms i x) *
      Joint.external CC (fun i => externalForm word j.val forms 0 i x)

theorem branchJet_eq (hY : Odd Y) (hM : 0 < M)
    (ha : 0 < A) (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2) :
    branchJet B T c ε word forms digits A M D g =
      cut B.K M ((heightPrefix T c word forms digits).2 ε) := by
  rw [branch_amplitude T c ε word forms digits hY hM (A^2+1) g,branchJet]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  have hb := Edge.multiplier_bounds hY j.isLt
  rw [readProduct_eq B ((T.path ε).main (T.seed ε)).ht _ _ _ _ ha
    (fun i => (hb i).1) (fun i => (hb i).2.1.trans hy) hc]

def branchRow (A M D g : ℕ) (i : Fin (M+1)) :=
  PowerSeries.coeff i.val (reprSeries M (branchJet B T c ε word forms digits A M D g))

theorem branchRow_eq (hY : Odd Y) (hM : 0 < M)
    (ha : 0 < A) (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2) (i : Fin (M+1)) :
    branchRow B T c ε word forms digits A M D g i =
      PowerSeries.coeff i.val ((heightPrefix T c word forms digits).2 ε) := by
  unfold branchRow
  rw [branchJet_eq B T c ε word forms digits hY hM ha hy hc]
  exact (cut_eq M _ _).mp (cut_repr M _) i.val i.isLt

end ECSolve.FineDigits.Signed
