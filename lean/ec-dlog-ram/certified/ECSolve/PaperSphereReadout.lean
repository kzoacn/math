import ECSolve.PaperSphereAlgorithm

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset Polynomial
variable (B : Presentation) (N : ℕ)

def unpack (x : Word) : B.K :=
  let q := B.p ^ ord B.p N N.log2
  (∑ i ∈ range B.degree, ((x i / (q:ℤ):ℤ):B.K)*B.modulus.gen^i) / ((N/q:ℕ):B.K)

theorem unpack_eq (hN : 0 < N) (x : Word) :
    unpack B N x = recover B N (decode B x) := by
  have hd : (decode B x).natDegree < (modulus B).natDegree := by
    rw [modulus_degree]
    exact decode_lt _ _
  have hh : (decode B x).degree < (modulus B).degree := by
    rw [degree_eq_natDegree (monic B).ne_zero]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hd)
  rw [unpack,ord_eq B N hN,min_eq_right (valuation_bound B N hN),recover,
    (modByMonic_eq_self_iff (monic B)).mpr hh,
    red]
  dsimp only
  congr 1
  rw [AdjoinRoot.lift_mk,divideCoeffs,eval₂_finsetSum]
  symm
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro i hs hr
    exact False.elim (mem_support_iff.mp hs (by rw [coeff_decode,ite_eq_right (mt mem_range.mpr hr)]))
  · intro i hr hs
    have hz := notMem_support_iff.mp hs
    rw [coeff_decode,ite_eq_left (mem_range.mp hr)] at hz
    simp [hz]
  · intro i _ hi
    simp [eval₂_monomial,coeff_decode,mem_range.mp hi]

open ECIdentity Uniqueness
variable {M : ℕ}

noncomputable def coefficient (i : Fin (M+1)) : Jet B.K M →+ B.K where
  toFun z := PowerSeries.coeff i.val (reprSeries M z)
  map_zero' := by
    have h : cut B.K M (reprSeries M 0) = cut B.K M 0 := by rw [cut_repr,map_zero]
    rw [(cut_eq M _ _).mp h i i.isLt,map_zero]
  map_add' x y := by
    have h : cut B.K M (reprSeries M (x+y)) =
        cut B.K M (reprSeries M x + reprSeries M y) := by rw [map_add,cut_repr,cut_repr,cut_repr]
    rw [(cut_eq M _ _).mp h i i.isLt,map_add]

theorem unpack_jet (hn : 0 < N) (P : Polynomial (RingAt B N)) (i : Fin (M+1))
    (x : Word) (hx : decode B x = reprPoly B N (P.coeff i.val)) :
    unpack B N x = coefficient B i (jetRecover B N M (cut _ M (P : PowerSeries _))) := by
  have h (R : Type) [CommRing R] (f : PowerSeries R) :
      PowerSeries.coeff i.val (reprSeries M (cut R M f)) = PowerSeries.coeff i.val f :=
    (cut_eq M _ _).mp (cut_repr _ _) i i.isLt
  change _ = PowerSeries.coeff i.val (reprSeries M _)
  rw [unpack_eq B N hn,hx,jetRecover,h,PowerSeries.coeff_mk,h,Polynomial.coeff_coe]

end ECSolve.ShortBox.Teich.RAM
