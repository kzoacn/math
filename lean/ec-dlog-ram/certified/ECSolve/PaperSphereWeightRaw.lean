import ECSolve.PaperSphereWeight
import ECSolve.PaperSphereCallsDirect
namespace ECSolve.FineDigits.SphereGrid
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset ShortBox Lifted
open Signed.Compress Newton.Formula PaperRate TraceCRT.BinaryPT Primary ECIdentity Digits
open PaperRate.LiftedSearch Teich
variable {a m g n ℓ k H B u : ℕ}

open Window Signed

theorem raw_limit (p : ℕ) : ∃ k, ∀ (D : CurveInput)
    (w : Word (input D).B (input D).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth D)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level (Sphere.A D) m) (σ : Fin (Edge.quotientCount w j.val) → Bool)
    (c : Coset m (2*Sphere.depth D)) {ℓ J lo hi : ℕ} [Fact ℓ.Prime]
    (b : SlotsFor (LiftedSearch.width D) m (Sphere.depth D) → ZMod ℓ),
    J ≤ Sphere.radius (radix D) (LiftedSearch.width D) →
    ℓ ≤ overhead p (bitSpan D.q) →
    2 < bitSpan D.q → hi ≤ 2^bitSpan D.q → ∀ hlt : lo < hi,
    let n := bitSpan D.q
    let a := LiftedSearch.width D
    let A := Sphere.A D
    let M := Sphere.truncation D
    let V := Signed.radius A m (Sphere.top D)
    let g := Sphere.depth D
    let z := scales (Grid.reduced l ℓ) V J (2*g)
    let s := gridPrecision A m V J (radix D) a (2*g) ℓ
    let F := Signed.Compress.forms w j r L σ c a A M
    let Q := Signed.Compress.phase (Signed.Compress.limit (Sphere.size D) A m (Sphere.top D))
      (RAM.addresses a (Newton.Formula.axes a m (2*g))) b
    let R := SphereGrid.rows a (radix D) c
    let H := overhead k n
    let x := request D w j l J ℓ hlt
    ∀ h < ℓ-1, ∀ i : Damping.Frequency z, RawLimit (rowSquares z R s)
      ((Q.scale ((h:ℚ)/(ℓ-1:ℕ))).add (rowPhase z R i))
      (augmentRow (radix D) F) x.1 x.2.1 x.2.2 H := by
  obtain ⟨a₀,ha₀⟩ := source_height p
  obtain ⟨b₀,hb₀⟩ := precision_bound p
  obtain ⟨_,_,c₀,hc₀⟩ := fits p
  obtain ⟨r₀,hr₀⟩ := actual_width
  obtain ⟨u,hu⟩ := gridInputs p
  have hs : Low (fun _ n => ceilSqrt n) :=
    ⟨1,fun _ _ _ => by rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono fun _ _ _ => le_ceilSqrt_sq _
  have ho (i) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  have z := ho u
  have hsize := ((((Low.const 2).mul z).add (Low.const 2)).mul (z.add (z.add z)))
  have hlen := ((Low.const 4).mul hn).mul (hn.pow r₀)
  have hlim := ((Low.const 4).mul (hn.pow b₀)).add (Low.const 32)
  obtain ⟨k,hk⟩ := ((((((ho a₀).add (ho c₀)).add hsize).add hn).add hlen).add hlim)
  refine ⟨k,?_⟩
  intro D w j r m L l σ c ℓ J lo hi _ b hJ hℓ hn₂ hhi hlt n a A M V g z s F Q R H x h hh i
  have hm : m ≤ 7*(input D).d := by
    have := Signed.dimension r L
    have := (Edge.counts j.isLt).1
    have := (Edge.counts j.isLt).2.1
    omega
  have hn' : 1 < n := bitSpan_gt_one _
  have hH : overhead a₀ n + overhead c₀ n + (2*overhead u n+2)*(overhead u n+
      (overhead u n+overhead u n)) + n + 4*n*n^r₀ + (4*n^b₀+32) ≤ H := hk 0 n hn'
  obtain ⟨hf,hS,hQ⟩ := ha₀ D w j r L l σ c b hJ hℓ
  obtain ⟨ha,hm',hg,_⟩ := hu D l w j hm hJ hℓ
  have hp : x.2.1+x.2.2+(Edge.quotientCount w j.val+1)+32 ≤ n^b₀ :=
    hb₀ D l w j hm hJ hℓ
  have he : Damping.exponent x.1 x.2.1 x.2.2 + 1 ≤ c₀*ceilSqrt n :=
    (hc₀ D l w j hn₂ hm hJ hℓ ((Nat.sub_le ..).trans hhi) hlt).2.2
  have hExp : 2^Damping.exponent x.1 x.2.1 x.2.2 ≤ overhead c₀ n := by
    rw [overhead,← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw (i) : Nat.clog 2 (Damping.lengths x.1 i) ≤ n+4*n*n^r₀ := by
    cases i using Fin.cases
    · exact (Nat.clog_le_of_le_pow ((Nat.sub_le hi lo).trans hhi)).trans (Nat.le_add_right ..)
    next i =>
      have hd : PaperRate.dimension n ≤ 4*n := (dim_bound n).trans
        (Nat.mul_le_mul_left _ (ceilSqrt_le_iff.mpr (Nat.le_self_pow (by decide) _)))
      have hl : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      exact (hr₀ D w j hn₂ hm i).trans
        ((Nat.mul_le_mul hd (Nat.pow_le_pow_left hl _)).trans (Nat.le_add_left ..))
  have h₀ : overhead a₀ (bitSpan D.q) ≤ H := by change overhead a₀ n ≤ H; omega
  refine ⟨by omega,by omega,?_,by omega,by omega,⟨fun j => (hS.weight j).mono h₀,
    fun j => (hS.form j).mono h₀⟩,(hQ h hh i).mono h₀,fun j => (hf j).mono h₀,?_,?_,?_⟩
  · refine le_trans ?_ (show (2*overhead u n+2)*(overhead u n+
      (overhead u n+overhead u n)) ≤ H by omega)
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hg) _)
      (Nat.add_le_add ha (Nat.add_le_add hm' hm'))
  · intro j
    cases j using Fin.cases
    · change (lo:ℤ).natAbs ≤ _
      rw [Int.natAbs_natCast]
      exact (hlt.le.trans hhi).trans (Nat.pow_le_pow_right (by decide) (show n ≤ H by omega))
    · exact Nat.zero_le _
  · intro j
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp ((hw j).trans (by omega))
  · intro y
    rw [Damping.scales,HalfGrid.levels,Fintype.card_fin,HalfGrid.cutoff]
    apply Nat.clog_le_of_le_pow
    let T := x.2.1+x.2.2+(Edge.quotientCount w j.val+1)+32
    have hL : Nat.clog 2 (4*T) ≤ 4*n^b₀ := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans
      (Nat.mul_le_mul_left _ hp)
    refine le_trans (b:=2^(1+((Nat.clog 2 (4*T)+1)/2)+(n+4*n*n^r₀))) ?_
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (hw y))

end ECSolve.FineDigits.SphereGrid
