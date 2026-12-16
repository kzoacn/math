import ECSolve.PaperSphereCallsTotal
namespace ECSolve.FineDigits.SphereGrid
open ShortBox ShortBox.Window TraceCRT.BinaryPT Windows ECIdentity.HalfGrid Finset
open PaperRate Damping

variable {n a b k r d M t : ℕ} {w : Fin d → Interval}

def PolyAt (n k a : ℕ) := a ≤ n^k
namespace PolyAt
theorem plus {i j : ℕ} (ha : PolyAt n i a) (hb : PolyAt n j b) (hn : 1 < n) :
    PolyAt n (max i j + 1) (a+b) := by
  unfold PolyAt at *
  rw [pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (show 2 ≤ n from hn))
  rw [mul_two]
  exact Nat.add_le_add (ha.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    (hb.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem times {i j : ℕ} (ha : PolyAt n i a) (hb : PolyAt n j b) :
    PolyAt n (i+j) (a*b) := by
  unfold PolyAt at *
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem const (hn : 1 < n) (c : ℕ) : PolyAt n c c :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)

theorem smaller (ha : PolyAt n k a) (h : b ≤ a) : PolyAt n k b := h.trans ha

theorem logarithm (ha : PolyAt n k a) : PolyAt n k (Nat.clog 2 a) :=
  ha.smaller (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)

theorem sharp (ha : PolyAt n k a) : Nat.clog 2 a ≤ Nat.clog 2 n*k := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact le_trans ha (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
end PolyAt

def scheduleSize (k r : ℕ) :=
  let c := max (max (max k k+1) (5+k)+1) (k+r)+1
  let o := 1024+(max c 32+1)
  let z := max (max (max (16+o) k+1) (20+k)+1) 32+1
  let y := 8+z+z
  let i := 8+(max (max (16+o) (max k ((8+y)+k)+1)+1) 32+1)
  max y (max (max (64+y) (4+i)+1) i+1)

theorem exponent_bound (hn : 1 < n) (hp : PolyAt n k (M+t+d+32))
    (hj : ∀ i, PolyAt n r (1+2*Damping.scales w M t i)) :
    exponent w M t ≤ Nat.clog 2 n * scheduleSize k r := by
  have hm : PolyAt n k M := hp.smaller (by omega)
  have ht : PolyAt n k t := hp.smaller (by omega)
  have hd : PolyAt n k (Fintype.card (Fin d)) := hp.smaller (by simp; omega)
  have hc : PolyAt n (k+r) (Nat.clog 2 (Fintype.card (Choices (Damping.scales w M t)))) := by
    rw [choices_card]
    refine (hd.times (show PolyAt n r (n^r) from le_rfl)).smaller ?_
    apply Nat.clog_le_of_le_pow
    rw [mul_comm (Fintype.card (Fin d)),pow_mul]
    apply (prod_le_prod (fun i _ => (show 1+2*Damping.scales w M t i ≤ n^r from hj i))).trans
    rw [prod_const,card_univ]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have ho := (PolyAt.const hn 1024).times
    (((((hm.plus ht hn).plus ((PolyAt.const hn 5).times hd) hn).plus hc hn).plus (PolyAt.const hn 32) hn))
  have hz := ((((PolyAt.const hn 16).times ho).plus ht hn).plus
    ((PolyAt.const hn 20).times hd) hn).plus (PolyAt.const hn 32) hn
  have hy := ((PolyAt.const hn 8).times hz).times hz
  have hs := (ht.plus (((PolyAt.const hn 8).times hy).times hd) hn).smaller
    (b:=Nat.clog 2 (sizeBound t (modes w M t) (Fintype.card (Fin d)))) (by
      apply Nat.clog_le_of_le_pow
      rw [sizeBound,pow_add,pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  have hi := (PolyAt.const hn 8).times
    ((((PolyAt.const hn 16).times ho).plus hs hn).plus (PolyAt.const hn 32) hn)
  have hf := ((PolyAt.const hn 64).times hy).plus ((PolyAt.const hn 4).times hi) hn
  have hu := hf.plus hi hn
  apply PolyAt.sharp
  exact max_le (le_trans hy (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    (le_trans hu (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem scale_bound (_hn : 1 < n) (hl : 2 ≤ Nat.clog 2 n)
    (hp : PolyAt n k (M+t+d+32))
    (i : Fin d) (hw : Nat.clog 2 (w i).len ≤ dimension n * Nat.clog 2 n ^ r) :
    1+2*Damping.scales w M t i ≤ (dimension n+1)*Nat.clog 2 n ^ (r+1+(k+5)) := by
  let L := Nat.clog 2 n
  let T := M+t+d+32
  have hT : Nat.clog 2 (4*T) ≤ 2 + L*k := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul_left 4 ((Nat.le_pow_clog (by decide) T).trans
      (Nat.pow_le_pow_right (by decide) hp.sharp))
  have hJ : Damping.scales w M t i ≤ 1 + ((Nat.clog 2 (4*T)+1)/2) + dimension n*L^r := by
    rw [Damping.scales,levels,Fintype.card_fin]
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.le_pow_clog (by decide) (w i).len).trans
      (Nat.pow_le_pow_right (by decide) hw))
  have hL : 2 ≤ L := hl
  have hx : 1 ≤ L^r := one_le_pow₀ (by omega)
  have hy : 2*k+12 ≤ L^(k+5) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hL _)
    rw [pow_add]
    have : k < 2^k := Nat.lt_two_pow_self
    omega
  change _ ≤ (dimension n+1)*L^_
  rw [pow_add _ (r+1),pow_succ]
  have hu := Nat.mul_le_mul_right L hx
  have hz : L + dimension n*L^r ≤ (dimension n+1)*(L^r*L) := by
    nlinarith [Nat.mul_le_mul_left (dimension n*L^r) hL]
  rw [← mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ hy)
  nlinarith only [hz,hL,hJ,hT,Nat.mul_le_mul_right k hz,
    Nat.zero_le (dimension n*L^r*k),Nat.zero_le (dimension n*L^r),
    show 2*((Nat.clog 2 (4*T)+1)/2) ≤ Nat.clog 2 (4*T)+1 by omega]


def windowR (k r : ℕ) := r+1+(k+5)
def windowP (k r : ℕ) := max (max 1 (2+(max (max 1 (4+k)+1) r+1))+1) (7+windowR k r)
def windowC (k r : ℕ) := scheduleSize k (windowP k r)
def windowK (k r : ℕ) := 2*windowC k r+1+2*windowP k r

theorem schedule_bounds {w : Fin (d+1) → Interval} (hn : 1 < n) (hl : 2 ≤ Nat.clog 2 n)
    (hd : d ≤ dimension n) (hp : PolyAt n k (M+t+(d+1)+32))
    (h0 : PolyAt n r (Nat.clog 2 (w 0).len))
    (hw : ∀ i : Fin d, Nat.clog 2 (w i.succ).len ≤ dimension n * Nat.clog 2 n ^ r) :
    Fintype.card (Choices (Damping.scales w M t)) ≤
      overhead (windowK k r) n * windows (2*windowR k r) (dimension n) n ∧
    exponent w M t + 1 ≤ Nat.clog 2 n ^ (1+(windowC k r+1)) ∧
    exponent w M t + 1 ≤ windowK k r *ceilSqrt n := by
  let c := windowC k r
  have hdim : PolyAt n 7 (dimension n+1) := by
    apply (show PolyAt n 7 (n^7) from le_rfl).smaller
    have hx := dim_bound n
    have hy : ceilSqrt n ≤ n := ceilSqrt_le_iff.mpr (Nat.le_self_pow (by decide) _)
    rw [show (7:ℕ) = 6+1 by decide,pow_succ]
    have hu : 64 ≤ n^6 := Nat.pow_le_pow_left hn 6
    nlinarith
  have hp' : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h01 : PolyAt n (windowP k r) (1+2*Damping.scales w M t 0) := by
    have hT := ((PolyAt.const hn 4).times hp).logarithm
    have h1 : Damping.scales w M t 0 ≤ 1 + Nat.clog 2 (4*(M+t+(d+1)+32)) + Nat.clog 2 (w 0).len := by
      rw [Damping.scales,levels,Fintype.card_fin]
      apply Nat.clog_le_of_le_pow
      rw [pow_add,pow_add]
      apply Nat.mul_le_mul _ (Nat.le_pow_clog (by decide) _)
      apply Nat.mul_le_mul_left 2
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 := (((PolyAt.const hn 1).plus hT hn).plus h0 hn).smaller h1
    have h3 := (PolyAt.const hn 1).plus ((PolyAt.const hn 2).times h2) hn
    exact le_trans h3 (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have htail := fun i => scale_bound hn hl hp (Fin.succ i) (hw i)
  have hj (i : Fin (d+1)) : PolyAt n (windowP k r) (1+2*Damping.scales w M t i) := by
    cases i using Fin.cases
    · exact h01
    next i =>
      have h := (hdim.times (show PolyAt n (windowR k r) (Nat.clog 2 n ^ (windowR k r)) from
        Nat.pow_le_pow_left hp' _)).smaller (htail i)
      exact le_trans h (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have ht : exponent w M t ≤ Nat.clog 2 n * c := exponent_bound hn hp hj
  have hs : Nat.clog 2 n ≤ 2*ceilSqrt n := by nlinarith [log_sq n,le_ceilSqrt_sq n]
  refine ⟨?_,?_,?_⟩
  · rw [choices_card,Fin.prod_univ_succ]
    have hg := groups_le (r:=windowR k r) hn (hd.trans (Nat.le_succ _))
      (J:=fun i => Damping.scales w M t i.succ) htail
    rw [choices_card] at hg
    apply Nat.mul_le_mul _ hg
    refine le_trans h01 ?_
    rw [overhead,← pow_mul]
    refine (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold windowK
    nlinarith [Nat.mul_le_mul_right (windowP k r) hs]
  · rw [pow_add _ 1,pow_one]
    have hz : c+1 ≤ Nat.clog 2 n ^ (c+1) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hl _)
    change _ ≤ _ * Nat.clog 2 n ^ (c+1)
    nlinarith
  · apply le_trans _ (Nat.mul_le_mul_right _ (show 2*c+1 ≤ windowK k r from Nat.le_add_right _ _))
    nlinarith [small_pos hn]
end ECSolve.FineDigits.SphereGrid
