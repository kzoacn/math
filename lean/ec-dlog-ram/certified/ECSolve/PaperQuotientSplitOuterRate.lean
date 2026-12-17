import ECSolve.PaperQuotientSplitOuterDegree
import ECSolve.PaperFineRate

namespace ECSolve.FineDigits.Signed.Compress
open ShortBox Lifted Grid
variable {A m D : ℕ → ℕ → ℕ}

theorem low_carry (ha : Low A) (hm : Low m) :
    Low (fun p n => carry (A p n) (cutoff (A p n) (m p n))) := by
  have hh : Low (fun p n => cutoff (A p n) (m p n)) :=
    (((Low.const 4).mul hm).mul (((ha.pow 2).add (Low.const 1)).pow 2)).mono fun _ _ _ =>
      Nat.div_le_self _ _
  have hr : Low (fun p n => (cutoff (A p n) (m p n)).sqrt) :=
    hh.mono fun _ _ _ => Nat.sqrt_le_self _
  exact (((Low.const 1).add ha).mul hr |>.mono
    (g := fun p n => digitLimit (A p n) (cutoff (A p n) (m p n)) / (A p n)^2)
    (fun _ _ _ => Nat.div_le_self _ _)).add (Low.const 1)

theorem low_radius (ha : Low A) (hm : Low m) (hd : Low D) :
    Low (fun p n => radius (A p n) (m p n) (D p n)) := by
  have h1 := (Low.const 4).mul hd
  have h2 := ((Low.const 1).add h1).add (Low.const 2)
  have h3 := ((((ha.pow 2).add (Low.const 1)).add h1).add (Low.const 2))
  have hg := (((Low.const 2).mul h2).add (Low.const 1)).add h3
  exact hm.mul ((hg.add (low_carry ha hm)).pow 2)

theorem low_outerFactor (ha : Low A) (hm : Low m) (hd : Low D) :
    Low (fun p n => outerFactor (A p n) (m p n) (D p n)) := by
  have hr : Low (fun p n => (radius (A p n) (m p n) (D p n)).sqrt) :=
    (low_radius ha hm hd).mono fun _ _ _ => Nat.sqrt_le_self _
  exact ((Low.const 10).mul hm).mul ((hr.add (low_carry ha hm)).pow 2)

end ECSolve.FineDigits.Signed.Compress
