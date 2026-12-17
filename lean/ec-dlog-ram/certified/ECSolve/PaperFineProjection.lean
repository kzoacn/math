import ECSolve.PaperFineHeight
import ECSolve.PaperFineChart

noncomputable section
namespace ECSolve.FineDigits
open ECIdentity Digits Finset TateAddition
attribute [local instance] Pullback.colOrder
variable {K R S : Type*} [Field K] [CommRing R] [CommRing S] {B a Y d : ℕ}

def ringBoxes (U : Edge.Values R a) (w : Word Y d) (v : Pullback.Forms B a) (u : Word B a) :=
  ∑ l : Fin a, ∑ j ∈ range (schedule w).length, ∑ z ∈ box u l,
    term w U.W U.C v z j * Pullback.evaluate U.c (external w v z j)

theorem eval_map (σ : R →+* S) (c : Edge.Label a → Rˣ) (q : Edge.Label a → ℤ) :
    σ (Pullback.evaluate c q) = Pullback.evaluate (unitMap σ ∘ c) q := by
  rw [Pullback.evaluate_prod,Pullback.evaluate_prod]
  change ((unitMap σ (∏ i, c i ^ q i) : Sˣ) : S) = _
  rw [map_prod]
  simp only [map_zpow,Function.comp_apply]

theorem map_boxes {σ : R →+* S} {U : Edge.Values R a} {U' : Edge.Values S a}
    (p : Degree.Maps σ U U') (w : Word Y d) (hY : Odd Y)
    (v : Pullback.Forms B a) (u : Word B a) :
    σ (ringBoxes U w v u) = ringBoxes U' w v u := by
  simp only [ringBoxes,map_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j hj => sum_congr rfl fun z _ => ?_
  have ho := (piece_bound (mem_range.mp hj)).2.1
  have hc : unitMap σ ∘ U.c = U'.c := funext p.external
  simp only [term,map_mul,map_prod,map_pow,p.ordinary,p.quotient _ hY,p.quotient _ ho,
    eval_map,hc]

variable (T : Family.Data (Col a) K) (c : Edge.Label a → Kˣ)
    (w : Word Y d) (hY : Odd Y) (v : Pullback.Forms B a) (u : Word B a)

theorem height_eq : heightPrefix T c w v u = ringBoxes (Degree.data T c) w v u := by
  simp only [heightPrefix,ringBoxes,eval_map]
  rfl

include hY in
theorem destination : (heightPrefix T c w v u).1 = sumBoxes (Degree.values T.F c) w v u := by
  rw [height_eq]
  exact map_boxes (Degree.dest_maps T c) w hY v u

include hY in
theorem branch (ε : Degree.Signs a) : (heightPrefix T c w v u).2 ε =
    ringBoxes (Degree.pathData T c ε) w v u := by
  rw [height_eq]
  exact map_boxes (Degree.branch_maps T c ε) w hY v u

end ECSolve.FineDigits
