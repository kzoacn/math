import ECSolve.PaperUniformizerLiftNode

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead TraceCRT.BinaryCircle
variable (B : Presentation) (N : ℕ) {d : ℕ}

def ord (p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if p^(k+1) ∣ n then k+1 else ord p n k

theorem ord_eq (hn : 0 < N) (k : ℕ) :
    ord B.p N k = min k (N.factorization B.p) := by
  induction k with
  | zero => simp [ord]
  | succ k ih =>
    simp only [ord,ih,B.prime_p.pow_dvd_iff_le_factorization hn.ne']
    split <;> omega

theorem valuation_bound (hn : 0 < N) : N.factorization B.p ≤ N.log2 := by
  have he : B.p^(N.factorization B.p) ∣ N :=
    (B.prime_p.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hx := ((Nat.pow_le_pow_left B.prime_p.two_le _).trans
    (Nat.le_of_dvd hn he)).trans_lt Nat.lt_log2_self
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hx)

def parameters :=
  let e := B.p^(B.degree * ord B.p N N.log2)
  (e*B.p,e)

theorem parameters_eq (hn : 0 < N) :
    parameters B N = (precision B N,B.p^height B N) := by
  simp only [parameters,ord_eq B N hn,min_eq_right (valuation_bound B N hn),
    precision,height,pow_succ]

def eta (d : ℕ) (i : Fin (d+1)) := B.atIndex (i.val+1)

theorem eta_inj (hd : d+1 < B.q) : Function.Injective (eta B d) := by
  intro i j he
  have := B.index_injective (i := i.val+1) (j := j.val+1) (by omega) (by omega) he
  exact Fin.ext (by omega)

theorem eta_ne (hd : d+1 < B.q) (i : Fin (d+1)) : eta B d i ≠ 0 := by
  have he : B.atIndex 0 = 0 := by
    apply VectorField.E.ext
    intro k
    change (B.atIndex 0).coeffs k = (VectorField.ofFn B.modulus.cs (fun _ : Fin B.degree => 0)).coeffs k
    simp [Presentation.atIndex]
  intro hx
  have := B.index_injective (i := i.val+1) (j := 0) (by omega) (by omega) (hx.trans he.symm)
  omega

noncomputable def etaUnit (hd : d+1 < B.q) (i : Fin (d+1)) : (RingAt B N)ˣ :=
  Units.map (lift B N).toMonoidHom (Units.mk0 (eta B d i) (eta_ne B hd i))

def point (q e d : ℕ) (i : Fin (d+1)) :=
  let y := eta B d i
  (liftWord B q e y,liftWord B q e y⁻¹)

theorem point_eq (hd : d+1 < B.q) (i : Fin (d+1)) :
    let y := point B (precision B N) (B.p^height B N) d i
    value B N y.1 = (etaUnit B N hd i).val ∧ value B N y.2 = (etaUnit B N hd i)⁻¹.val := by
  dsimp only [point]
  rw [lift_value B N rfl,lift_value B N rfl]
  exact ⟨rfl,rfl⟩

end ECSolve.ShortBox.Teich.RAM
