import ECSolve.PaperSphereCallsTariff
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm Finset Damping FineDigits PaperRate TraceCRT.BinaryPT
open Windows ECIdentity.ShortWindow
open ECIdentity.HalfGrid (Choices)
variable {l d N H M t : ℕ} {S : Squares l N} {Q : Quad l} {F : Row l d} {w : Fin d → Interval}

def executeWork (l N : ℕ) (w : Fin d → Interval) (M t : ℕ) :=
  let e := exponent w M t
  let p := budget (d:=d) e (outer w M t) (inner w M t) (first w M t)
  ∑ _ : Choices (scales w M t), ∑ _ ∈ range (outer w M t+1),
    ∑ _ ∈ range (inner w M t+1), ∑ _ : Fin d → Bool,
      foldBranches (m:=d+d) e fun _ T =>
        Fintype.card (Frequency (axes T (e+1) e)) * tariff (load l N T (e+1) e p t)

def allowance (H : ℕ) :=
  8*room H + H*2^33 + inputScale (room H) + inputPrec (room H)

theorem allowance_low {f : ℕ → ℕ → ℕ} (hf : Low f) :
    Low (fun p q => allowance (f p q)) := by
  have C := Low.const
  have h : Low (fun p q => room (f p q)) := (C 1024).mul ((hf.add (C 1)).pow 2)
  have hb := (((h.add h).add (C 2)).mul (h.mul h)).add h
  have hs : Low (fun p q => inputScale (room (f p q))) :=
    (((h.add hb).add (h.mul h)).add (C 12))
  have hp : Low (fun p q => inputPrec (room (f p q))) :=
    (((h.add (C 4)).add h).add (hb.add (h.mul (h.add (h.add ((C 5).mul hs))))))
  exact ((((C 8).mul h).add (hf.mul (C (2^33)))).add hs).add hp

theorem load_le (h : RawLimit S Q F w M t H) (hl : l ≤ H) :
    let e := exponent w M t
    let p := budget (d:=d) e (outer w M t) (inner w M t) (first w M t)
    ∀ T : Tree (d+d) (treeDepth e), coeffBits T (e+1) e ≤ H →
      Fintype.card (Frequency (axes T (e+1) e)) ≤ H →
      load l N T (e+1) e p t ≤ allowance H := by
  intro e p T hc hf
  have hh : H ≤ room H := in_room
  obtain ⟨_,_,_,_,hn,hp⟩ := stage_data h
  have hx := tree_precision (h.dim.trans hh) hn (hf.trans (hh.trans Nat.lt_two_pow_self.le))
    (h.mass.trans hh) hp (hc.trans hh)
  have ht : 2^(e+1+32) ≤ H*2^33 := by
    rw [Nat.add_assoc,pow_add]
    exact Nat.mul_le_mul_right _ h.exponent
  have hN := h.size
  have hd := h.dim
  have hm := h.mass
  unfold load allowance
  dsimp only [e,p] at *
  omega

theorem executeWork_le (u k : ℕ) :
    ∃ v, ∀ {q l d N M t : ℕ} (S : Squares l N) (Q : Quad l) (F : Row l d)
      (w : Fin d → Interval), 1 < q → d ≤ dimension q + 1 →
      exponent w M t+1 ≤ k*ceilSqrt q →
      span (d+d) (treeDepth (exponent w M t))+l ≤ k*ceilSqrt q →
      RawLimit S Q F w M t (overhead u q) →
      executeWork l N w M t ≤ gaussianCalls w M t * overhead v q := by
  obtain ⟨a,ha⟩ := coeffBits_uniform k
  let b := 500*k+150
  let U := u+a+b+k
  have ho : Low (fun _ q => overhead U q) := ⟨U,fun _ _ _ => le_rfl⟩
  obtain ⟨v,hv⟩ := tariff_low (allowance_low ho)
  refine ⟨v,?_⟩
  intro q l d N M t S Q F w hq hd he hr h
  let e := exponent w M t
  have hdim : d+d ≤ k*ceilSqrt q := (Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ l).trans hr)
  have hg : RawLimit S Q F w M t (overhead U q) :=
    h.mono (Nat.pow_le_pow_right (by positivity) (by unfold U; omega))
  have hl : l ≤ overhead U q := by
    rw [overhead,← pow_mul,mul_comm]
    exact (((Nat.le_add_left l _).trans hr).trans
      (Nat.mul_le_mul_right _ (show k ≤ U by unfold U; omega))).trans Nat.lt_two_pow_self.le
  simp only [executeWork,gaussianCalls,sum_mul]
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
  refine fold_charge _ hg.large hg.dim (stage_data hg).1 ?_
  intro I T _
  have hc : coeffBits T (e+1) e ≤ overhead U q :=
    (ha hq hdim he T e).trans (Nat.pow_le_pow_right (by positivity) (by unfold U; omega))
  have hf : Fintype.card (Frequency (axes T (e+1) e)) ≤ overhead U q := by
    rw [responses_eq,overhead,← pow_mul,mul_comm]
    exact (responses_le _ _ _ _).trans (Nat.pow_le_pow_right (by decide)
      ((SphereGrid.response_le hq hd he).trans
        (Nat.mul_le_mul_right _ (show b ≤ U by unfold U; omega))))
  exact Nat.mul_le_mul_left _ ((tariff_mono (load_le hg hl T hc hf)).trans (hv 0 q hq))
end ECSolve.ShortBox.Window
