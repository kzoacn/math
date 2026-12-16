import ECSolve.PaperQuotientSplitRead
import ECSolve.DegreeBoxes
import ECSolve.TraceReadDensePT

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Uniqueness ShortBox Teich Primary Digits TraceRead.Dense
attribute [local instance] Pullback.colOrder
variable (B : Presentation) {A M g D Y d n a : ℕ}
  (T : Family.Data (Col a) B.K)
  (c : Edge.Label a → B.Kˣ) (word : Word Y d)
  (v : Pullback.Forms n a) (u : Word n a)

def rows (A M D g : ℕ) (ε : Degree.Signs a) :=
  List.ofFn (branchRow B T c ε word v u A M D g)

theorem rows_eq (hY : Odd Y) (hM : 0 < M)
    (ha : 0 < A) (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2) (ε : Degree.Signs a) :
    cut B.K M (decode (rows B T c word v u A M D g ε) : PowerSeries B.K) =
      cut B.K M ((heightPrefix T c word v u).2 ε) := by
  apply (cut_eq M _ _).mpr
  intro i hi
  rw [Polynomial.coeff_coe,coeff_getD,rows,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simpa [hi] using branchRow_eq B T c ε word v u hY hM ha hy hc ⟨i,hi⟩


def columns (M : ℕ) (i : Col a) (s : Bool) :=
  List.ofFn (fun j : Fin (M+1) => PowerSeries.coeff j.val (T.Y i s))

theorem columns_eq (M : ℕ) (i : Col a) (s : Bool) :
    cut B.K M (decode (columns B T M i s) : PowerSeries B.K) = cut B.K M (T.Y i s) := by
  apply (cut_eq M _ _).mpr
  intro j hj
  rw [Polynomial.coeff_coe,coeff_getD,columns,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [hj]

def evaluate (A D g : ℕ) :=
  let r := order Y d n a
  Degree.System.evaluate (Columns.indices a) r T.y₀ (columns B T (2*r))
    (rows B T c word v u A (2*r) D g)

theorem evaluate_eq {ha : 0 < a} {h : Col a → ℕ}
    (ht : T.Positions) (hY : Odd Y) (hd : 0 < d)
    (hv : ∀ m j, Admissible word m j → Represents ha h m j (v m j))
    (hA : 0 < A) (hy : Y ≤ (A^2+1)^g)
    (hc : 2*order Y d n a ≤ D*((A^2+1)^g)^2) :
    evaluate B T c word v u A D g = sumBoxes (Degree.values T.F c) word v u := by
  have hM : 0 < 2*order Y d n a := by unfold order Degree.exponent; positivity
  exact (Degree.System.evaluate_correct (Degree.colLayout a) T.valid (recoverable ht hY hv c u)
    (columns_eq B T _) (rows_eq B T c word v u hY hM hA hy hc)).trans
      (destination T c word hY v u)

end ECSolve.FineDigits.Signed
