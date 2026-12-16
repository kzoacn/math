import ECSolve.PaperSphereCallsRank
namespace ECSolve.FineDigits.SphereGrid
open ShortBox PaperRate TraceCRT.BinaryPT PaperRate.LiftedSearch Primary

theorem levels_le {A n m g : ℕ} (hn : 1 < n) (hm : m ≤ 7*dimension n)
    (hg : dimension n*g ≤ 5*ceilSqrt n) :
    (8*(2*g+2)*(cutoff A m+1))^(2*g) ≤ overhead 320 n * ((A^2+1)^g)^4 := by
  have hp : 0 < dimension n := SizeRate.tunedDim_pos (by decide) (by decide) hn
  have hl : ceilSqrt n ≤ n := ceilSqrt_le_iff.mpr (Nat.le_self_pow (by decide) _)
  have h1 := (Nat.le_mul_of_pos_left g hp).trans hg
  have h2 := dim_bound n
  let L := Nat.clog 2 n
  have hL : 1 ≤ L := Nat.clog_pos (by decide) hn
  have hx : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have hu : 128*n ≤ 2^(8*L) := by
    refine le_trans (b:=2^(7+L)) (by rw [pow_add]; exact Nat.mul_le_mul_left 128 hx) ?_
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ha : cutoff A m+1 ≤ (4*m+1)*(A^2+1)^2 := by
    unfold cutoff
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_le_self _ _) (one_le_pow₀ (by omega))
  have hb : 8*(2*g+2)*(4*m+1) ≤ 2^(16*L) := by
    rw [show 16*L=8*L+8*L by omega,pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine (Nat.pow_le_pow_left (le_trans (c:=2^(16*L)*((A^2+1)^2)) (Nat.mul_le_mul_left (8*(2*g+2)) ha)
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hb)) (2*g)).trans ?_
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,show 2*(2*g)=g*4 by ring]
  apply Nat.mul_le_mul_right
  rw [overhead,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have ht : L ≤ 2*dimension n := clog_dim hn
  nlinarith only [Nat.mul_le_mul_right g ht,hg]

private def cap (k : ℕ) (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (p n : ℕ) :=
  min (f ((Encodable.decode p).getD default)) (overhead k n)

private theorem cap_low (k : ℕ) (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : Low (cap k f) :=
  ⟨k,fun _ _ _ => min_le_right _ _⟩

theorem period_head (k : ℕ) :
    ∃ j, ∀ {A m D g J n : ℕ}, 1 < n → A ≤ overhead k n → m ≤ overhead k n →
      D ≤ overhead k n → g ≤ overhead k n → J ≤ overhead k n →
      let f := 8*(2*g+2)
      f*(J+1)*(f*(Signed.radius A m D+1)) ≤ overhead j n := by
  have hf := (Low.const 8).mul (((Low.const 2).mul (cap_low k (·.2.2.2.1))).add (Low.const 2))
  have hv := Signed.Compress.low_radius (cap_low k (·.1)) (cap_low k (·.2.1)) (cap_low k (·.2.2.1))
  obtain ⟨j,hj⟩ := (hf.mul ((cap_low k (·.2.2.2.2)).add (Low.const 1))).mul
    (hf.mul (hv.add (Low.const 1)))
  refine ⟨j,?_⟩
  intro A m D g J n hn ha hm hd hg hJ
  simpa only [cap,Encodable.encodek,Option.getD_some,min_eq_left ha,min_eq_left hm,
    min_eq_left hd,min_eq_left hg,min_eq_left hJ] using hj (Encodable.encode (A,m,D,g,J)) n hn

theorem periods_bound : ∃ k, ∀ (D : CurveInput) {m J : ℕ},
    m ≤ 7*(input D).d → J ≤ Sphere.radius (radix D) (LiftedSearch.width D) →
    let n := bitSpan D.q
    periods (Sphere.A D) m (Signed.radius (Sphere.A D) m (Sphere.top D)) J (2*Sphere.depth D)
      ≤ overhead k n * Sphere.Y n ^ 4 := by
  obtain ⟨k,hk⟩ := Sphere.limits
  obtain ⟨i,hi⟩ := Sphere.repetitions
  obtain ⟨j,hj⟩ := period_head (k+i)
  refine ⟨j+(320+k*4),?_⟩
  intro D m J hm hJ n
  have hn : 1 < n := bitSpan_gt_one _
  obtain ⟨_,_,ha,hm',hg,ht,_,hY⟩ := hk D
  have hk' : overhead k n ≤ overhead (k+i) n :=
    Nat.pow_le_pow_right (by positivity) (Nat.le_add_right _ _)
  have hi' : overhead i n ≤ overhead (k+i) n :=
    Nat.pow_le_pow_right (by positivity) (Nat.le_add_left _ _)
  have hh := hj hn (ha.trans hk') ((hm.trans hm').trans hk') (ht.trans hk') (hg.trans hk')
    (hJ.trans ((Nat.le_succ _).trans ((hi D).trans hi')))
  have hl := (levels_le (A:=Sphere.A D) hn hm (Sphere.depth_bound D)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY 4))
  unfold periods
  dsimp only
  rw [← mul_assoc]
  refine (Nat.mul_le_mul hh hl).trans_eq ?_
  dsimp only [n]
  rw [mul_pow]
  unfold overhead
  rw [pow_add,pow_add,pow_mul]
  ring
end ECSolve.FineDigits.SphereGrid
