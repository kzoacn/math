import ECSolve.HKZProgram

/-!
# Successive Schur complements as a bounded binary loop

The suffix of size k is computed by discarding one leading direction
at each pass. Its common denominator and entry widths are controlled
by the same scaled-minor invariant as the outer recursion.
-/

namespace ECSolve.HKZ

open DLog.RationalGeometry (QMat)
open DLog.GramMatrix (Valid)
open DLog.Kannan (project)
open ECSolve.TraceCRT.BinaryPT

variable {n k d p h : ℕ}

def suffix (k : ℕ) : {n : ℕ} → QMat n → QMat k
  | 0, G => if e : k = 0 then e.symm ▸ G else 0
  | n+1, G => if e : k = n+1 then e.symm ▸ G else suffix k (project G)

theorem suffix_self (G : QMat n) : suffix n G = G := by
  cases n <;> rw [suffix, dif_pos rfl]

theorem suffix_lower (G : QMat (n+1)) (h : k ≤ n) :
    suffix k G = suffix k (project G) := by
  rw [suffix, dif_neg (by omega : k ≠ n+1)]

theorem suffix_project (G : QMat n) (h : k < n) :
    suffix k G = project (suffix (k+1) G) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [suffix_lower G (by omega : k ≤ n)]
    by_cases he : k = n
    · subst k
      rw [suffix_self, suffix_self]
    · rw [suffix_lower G (by omega : k+1 ≤ n)]
      exact ih (project G) (by omega)

theorem Height.suffix {G : QMat n} (hs : Height G d p h) (hk : k ≤ n) :
    Height (ECSolve.HKZ.suffix k G) d (p + (n-k)*(d+h)) h := by
  induction n generalizing p with
  | zero =>
    obtain rfl : k = 0 := by omega
    simpa only [suffix_self, Nat.sub_self, zero_mul, add_zero] using hs
  | succ n ih =>
    by_cases he : k = n+1
    · subst k
      simpa only [suffix_self, Nat.sub_self, zero_mul, add_zero] using hs
    have hkn : k ≤ n := by omega
    rw [suffix_lower G hkn, Nat.succ_sub hkn, Nat.succ_mul]
    exact (ih hs.project hkn).mono le_rfl (by omega) le_rfl

def suffixBits (n h : ℕ) := n*(h*n*n+h) + h*n*n + h

theorem suffix_width {G : QMat n} (hg : Valid G) (hk : k ≤ n) :
    (encode (suffix k G)).width ≤ qWidth n (suffixBits n (encode G).width) := by
  have hw := ((height_of_width hg).suffix hk).width
  apply hw.trans
  apply qWidth_mono hk
  unfold suffixBits
  rw [zero_add]
  gcongr
  exact Nat.sub_le _ _

namespace Program

variable {I : Type} {X : I → Tree} {r m b : I → ℕ} {G : ∀ i, QMat (r i)}

theorem suffixBits_small (hs : Small X r) (hh : Small X b) :
    Small X (fun i => suffixBits (r i) (b i)) :=
  let hd := (hh.mul hs).mul hs
  ((hs.mul (hd.add hh)).add hd).add hh

theorem suffix_program (hr : P X r) (hs : Small X r) (hG : P X G)
    (hv : ∀ i, Valid (G i)) (hm : P X m) (hle : ∀ i, m i ≤ r i) :
    P X (fun i => suffix (m i) (G i)) := by
  let st := fun i j => suffix (r i - j) (G i)
  have hlen := hr.nsub hm
  have hsmall : Small X (fun i => r i - m i) := hs.mono fun _ => Nat.sub_le _ _
  obtain ⟨b, hb⟩ := qWidth_small hs (suffixBits_small hs hG.width)
  refine (hlen.loop (A := fun i j => QMat (r i - j)) hsmall st
    ⟨b, fun i j _ => (suffix_width (hv i) (Nat.sub_le (r i) j)).trans (hb i)⟩ ?_ ?_).of_encode ?_
  · exact hG.congr fun i => (suffix_self _).symm
  · intro J Y σ hσ j hj hp ht
    let u := fun t => r (σ t) - (j t + 1)
    have hu : P Y u := (hr.pull hσ).nsub hp.succ
    have hs' : Small Y u := (hs.pull hσ).mono fun _ => Nat.sub_le _ _
    have ht' : P Y (fun t => suffix (u t + 1) (G (σ t))) := by
      apply ht.of_encode
      intro t
      exact congrArg (fun k => encode (suffix k (G (σ t))))
        (show r (σ t) - j t = u t + 1 by have := hj t; unfold u; omega)
    apply (project hu hs' ht').congr
    intro t
    exact (suffix_project (G (σ t)) (show u t < r (σ t) by
      have := hj t; unfold u; omega)).symm
  · intro i
    exact congrArg (fun k => encode (suffix k (G i))) (Nat.sub_sub_self (hle i))

end Program
end ECSolve.HKZ
