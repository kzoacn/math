import ECSolve.PaperQuotientSplitSeparated

namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Finset ShortBox Lifted Grid TateAddition
variable {R S : Type*} [CommRing R] [CommRing S] {M A B g m h k D : ℕ} {t : R}
  (q : Fin k → Choice g) (u : Fin h → Rˣ) (z : Fin k → Rˣ) (b : Fin k → ℕ)
  (e : Layout (Slots h q) (Fin k) m)

theorem map_cell (f : R →+* S) (z : Rˣ) (b : ℕ) (r : Choice g) (p : ℤ × ℤ) :
    f (cell B M t z b False r p) = cell B M (f t) (unitMap f z) b False r p := by
  have hn : unitMap f (-1) = -1 := by
    ext
    change f (-1) = -1
    simp
  cases r <;> simp only [cell,ite_false,unpaired,geomPiece,band,half,mono,Boxes.B,Boxes.A,
    apply_ite f,map_sub,map_mul,map_pow,map_neg,map_one,map_zero,zp_map,hn]

theorem map_amplitude (f : R →+* S) :
    f (amplitude q u z b B M t) =
      amplitude q (unitMap f ∘ u) (unitMap f ∘ z) b B M (f t) := by
  simp only [amplitude,extraTheta,total,theta,map_prod,map_mul,map_sum,map_cell,
    Boxes.B,Boxes.A,apply_ite f,map_neg,map_pow,map_one,zp_map,Function.comp_apply]

theorem recover_amplitude (l : Level A m)
    (ht : t^(M+1) = 0) (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2)
    (f : R →+* S) (recover : R → S)
    (hr : ∀ x, recover ((Free.mass l (2*g) (levels e q):R) * x) = f x) :
    recover (∑ s ∈ Fintype.piFinset (fun j => signs (q j)),
      ∑ p ∈ Free.space A (radius A m D) (2*g) (levels e q),
        (Grid.coeff l p:R) * separated q u z b e M (A^2+1) t s (output A (levels e q) p)) =
      amplitude q (unitMap f ∘ u) (unitMap f ∘ z) b (A^2+1) M (f t) := by
  rw [separated_sum _ _ _ _ _ _ ht ha hb hy hc,hr,map_amplitude]

end ECSolve.FineDigits.Signed
