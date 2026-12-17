import ECSolve.PaperSphereCallsDirect
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset Damping FineDigits PaperRate TraceCRT.BinaryPT
open Windows ECIdentity.ShortWindow
open ECIdentity.HalfGrid (Choice Choices)
variable {l d m n N H M t : ℕ} {S : Squares l N} {Q : Quad l} {F : Row l d} {w : Fin d → Interval}

theorem stage_data (h : RawLimit S Q F w M t H) :
    let e := exponent w M t
    let R := Damping.radius w M t
    let A := first w M t
    let B := outer w M t
    let C := inner w M t
    e+1 ≤ H ∧ 8*R*R ≤ H ∧ A+C ≤ H ∧ B ≤ H ∧
    count (treeDepth e)+1 ≤ room H ∧ budget (d:=d) e B C A ≤ room H := by
  intro e R A B C
  have h1 : max (8*R*R) (A+C) ≤ H := (Nat.le_pow_clog (by decide) _).trans h.exponent
  have h2 : B ≤ R := by unfold R B Damping.radius; omega
  have h3 : R ≤ 8*R*R := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) R]
  have he : e+1 ≤ H := Nat.lt_two_pow_self.trans_le h.exponent
  have hu : Nat.clog 2 (e+1) ≤ H := le_trans (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) he
  have hc : Nat.clog 2 ((2*(A+C))^C) ≤ 2*H*H := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (le_trans (show 2*(A+C) ≤ 2*H by omega) Nat.lt_two_pow_self.le) C).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have hd := h.dim
  refine ⟨he,by omega,by omega,by omega,?_,?_⟩
  · unfold treeDepth room
    rw [count_eq]
    nlinarith
  unfold budget Endpoint.pathBits ECIdentity.HalfGrid.guard room
  nlinarith only [hc,show B ≤ H by omega,Nat.zero_le H,Nat.mul_le_mul hd (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hu) 36)]

theorem direct_limit (h : RawLimit S Q F w M t H) (C : Choices (scales w M t))
    {j i : ℕ} (hj : j ≤ outer w M t) (hi : i ≤ inner w M t) :
    let e := exponent w M t
    let R := Damping.radius w M t
    let A := first w M t
    let B := outer w M t
    let n := treeDepth e
    let k := span (d+d) n
    ∀ T : Tree (d+d) n, LeafSmall (room H) T → coeffBits T (e+1) e ≤ H →
      Fintype.card (Frequency (axes T (e+1) e)) ≤ 2^H →
    TreeLimit (extendSquares k S) (extendQuad k (signPhase C Q)) (2+(j:ℚ)/(64*B)) (8*R)
      (A+i) (selected C F w n) (Endpoint.lower d (8*R*R)) (Endpoint.upper d (8*R*R) (A+i))
      (headRow (d+d) n l) (tailRows (d+d) n l) T (e+1) e
      (budget (d:=d) e B (inner w M t) A) t (room H) := by
  intro e R A B n k T hT hc hf
  obtain ⟨he,hr,ha,hb,hd,hp⟩ := stage_data h
  change 8*R*R ≤ H at hr
  change A+inner w M t ≤ H at ha
  have hx : H ≤ room H := in_room
  have hy : H ≤ 2^room H := hx.trans Nat.lt_two_pow_self.le
  have hz : 8*R ≤ H := by nlinarith only [hr,Nat.le_self_pow (by decide : 2 ≠ 0) R]
  have hM : A+i ≤ H := by omega
  refine ⟨h.large.trans hx,h.dim.trans hx,hd,h.size.trans hx,he.trans hx,h.mass.trans hx,hp,
    hc.trans hx,hf.trans (Nat.pow_le_pow_right (by decide) hx),hT,?_,
    extend_quad (signed_height h C) _,?_,?_,hM.trans hy,selected_height h C,?_,?_,?_⟩
  · exact ⟨fun u => (h.input.weight u).mono hx,fun u => extend_aff ((h.input.form u).mono hx) _⟩
  · have h₂ : RatBound 2 1 := by constructor <;> decide
    have h₆₄ : RatBound 64 6 := by constructor <;> decide
    exact (h₂.add (LLL.rb_div (LLL.rb_nat ((hj.trans hb).trans Nat.lt_two_pow_self.le))
      (h₆₄.mul (LLL.rb_nat (hb.trans Nat.lt_two_pow_self.le))))).mono (by unfold room; nlinarith)
  · rw [← Nat.cast_ofNat (n:=8),← Nat.cast_mul]
    exact LLL.rb_nat (hz.trans hy)
  · intro u
    cases u using Fin.addCases <;>
      simp only [Endpoint.lower,Endpoint.upper,Fin.append_left,Fin.append_right,Int.natAbs_neg,
        Int.natAbs_natCast,Int.natAbs_zero] <;> omega
  · exact fun _ => (Aff.Height.coord _).mono (Nat.zero_le _)
  · exact fun _ _ => ⟨(Aff.Height.coord _).mono (Nat.zero_le _),
      (Aff.Height.coord _).mono (Nat.zero_le _)⟩
end ECSolve.ShortBox.Window
