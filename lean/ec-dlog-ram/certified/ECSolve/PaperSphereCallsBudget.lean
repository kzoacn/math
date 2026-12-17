import ECSolve.PaperSphereCallsPeriods
namespace ECSolve.FineDigits.SphereGrid
open ShortBox ShortBox.Window TraceCRT.BinaryPT Windows ECIdentity.HalfGrid Finset
open PaperRate
variable {n m e d r s k : ℕ}

theorem groups_le (hn : 1 < n) (hd : d ≤ dimension n+1)
    {J : Fin d → ℕ} (hj : ∀ i, 1+2*J i ≤ (dimension n+1)*Nat.clog 2 n ^ r) :
    Fintype.card (Choices J) ≤ windows (2*r) (dimension n) n := by
  have hp : 0 < dimension n := SizeRate.tunedDim_pos (by decide) (by decide) hn
  have hl := Nat.clog_pos (by decide : 1 < 2) hn
  rw [choices_card]
  refine (prod_le_prod (fun i _ => hj i)).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow,windows,← pow_mul,← pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd)
    (Nat.pow_le_pow_right hl (by nlinarith [Nat.mul_le_mul_left r hd]))

theorem response_le (hn : 1 < n) (hd : d ≤ dimension n+1) (he : e+1 ≤ k*ceilSqrt n) :
    responseBits (d+d) (treeDepth e) (e+1) e ≤ (500*k+150)*ceilSqrt n := by
  let x := Nat.clog 2 (e+1)
  let y := sizeBits (d+d)
  have hp := small_pos hn
  have hm := dim_bound n
  have hx : x^2 ≤ 4*(e+1) := log_sq _
  have hy : y^2 ≤ 4*(d+d+1) := log_sq _
  have hb : sizeBits (4*x+1) ≤ 4*x+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  unfold responseBits
  rw [count_eq,treeDepth,show 2*(2*Nat.clog 2 (e+1))=4*x by unfold x; ring]
  change (3+sizeBits (4*x+1))*(4*x+1+1)+(y+2*e+(5*(e+1)+2*x*(2*y+61))) ≤ _
  have h1 := Nat.mul_le_mul_right (4*x+1+1) hb
  nlinarith only [hp,hm,hx,hy,he,hd,h1,Nat.le_self_pow (by decide : 2 ≠ 0) x,
    Nat.le_self_pow (by decide : 2 ≠ 0) y,sq_nonneg ((x:ℤ)-y)]

theorem paths_le (hn : 1 < n) (hd : d ≤ dimension n+1) (he : e+1 ≤ Nat.clog 2 n ^ s) :
    d + Endpoint.pathBits d e ≤ (365+240*s)*ceilSqrt n := by
  have hp := small_pos hn
  have hm := dim_bound n
  have hd' : d ≤ 2*dimension n := by
    have : 0 < dimension n := SizeRate.tunedDim_pos (by decide) (by decide) hn
    omega
  unfold Endpoint.pathBits
  have h1 := Nat.mul_le_mul hd' (log_head he)
  nlinarith only [h1,Nat.mul_le_mul_right s (dim_log hn),hd,hp,hm]

theorem stage_le (w : Fin d → Interval) (M t : ℕ) :
    (Damping.outer w M t+1)*(Damping.inner w M t+1) ≤ 2^(2*(Damping.exponent w M t+1)) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2)
    (max (Damping.modes w M t) (Damping.first w M t+Damping.inner w M t))
  have ho : Damping.outer w M t ≤ Damping.modes w M t := by
    unfold Damping.modes Damping.radius
    nlinarith
  rw [Damping.exponent,two_mul,pow_add,pow_succ]
  have hh := Nat.one_le_two_pow (n := Nat.clog 2
    (max (Damping.modes w M t) (Damping.first w M t+Damping.inner w M t)))
  exact Nat.mul_le_mul (by omega) (by omega)

theorem gaussian_le (hn : 1 < n) (hd : d ≤ dimension n+1)
    (w : Fin d → Interval) (M t : ℕ)
    (hj : Fintype.card (Choices (Damping.scales w M t)) ≤ overhead k n * windows (2*r) (dimension n) n)
    (he : Damping.exponent w M t+1 ≤ Nat.clog 2 n ^ s)
    (hk : Damping.exponent w M t+1 ≤ k*ceilSqrt n) :
    gaussianCalls w M t ≤ overhead (k+(502*k+515+240*s)) n * windows (2*r) (dimension n) n := by
  refine (gaussianCalls_le w M t).trans ?_
  rw [mul_assoc,← mul_assoc (Damping.outer _ _ _ + 1)]
  have ho : overhead (k+(502*k+515+240*s)) n * windows (2*r) (dimension n) n =
      overhead k n * windows (2*r) (dimension n) n * overhead (502*k+515+240*s) n := by
    unfold overhead
    rw [pow_add,mul_right_comm]
  rw [ho]
  apply Nat.mul_le_mul hj
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (stage_le w M t)) (le_refl _)).trans ?_
  rw [← pow_add,← pow_add,← pow_add,overhead,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [hk,paths_le hn hd he,response_le hn hd hk]

end ECSolve.FineDigits.SphereGrid
