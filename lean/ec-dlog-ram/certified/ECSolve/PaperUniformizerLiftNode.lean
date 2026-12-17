import ECSolve.PaperUniformizerLiftInverse
import ECSolve.PaperQuotientSplitNewtonNodes

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Uniqueness FineDigits FineDigits.Signed.Compress Polynomial
variable (B : Presentation) (N M : ℕ) {q n : ℕ}

def horner (q : ℕ) (x : Buffer) (y : Word) : ℕ → ℕ → Word
  | _,0 => 0
  | i,k+1 => plus B.degree q (mul B q (horner q x y (i+1) k) y) (x i)

variable (hq : q = precision B N)
include hq

theorem horner_value (x : Buffer) (y : Word) (i k : ℕ) :
    value B N (horner B q x y i k) =
      ∑ j ∈ range k, value B N (x (i+j)) * value B N y ^ j := by
  induction k generalizing i with
  | zero => simp [horner,zero_value]
  | succ k ih =>
    rw [horner,plus_value B N hq,mul_value B N hq,ih,sum_range_succ',sum_mul,pow_zero,
      Nat.add_zero,mul_one]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ,← mul_assoc,show i+1+j = i+(j+1) by omega]

omit hq in
theorem atNode_eq (x : Buffer) (y : RingAt B N) :
    atNode B N M y (readJet B N M x) =
      ∑ i ∈ range (M+1), value B N (x i)*y^i := by
  rw [atNode,encode,eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt _ M)]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have he := (cut_eq M _ _).mp (cut_repr M (readJet B N M x)) i h
  change PowerSeries.coeff i (reprSeries M (readJet B N M x)) =
    PowerSeries.coeff i (PowerSeries.mk (fun j => value B N (x j))) at he
  rw [PowerSeries.coeff_trunc,ite_eq_left h,PowerSeries.coeff_mk,proj_repr,he,PowerSeries.coeff_mk]

def node (q M : ℕ) (y : Word) (x : Buffer) :=
  canonical B.degree q (horner B q x y 0 (M+1))

theorem node_eq (x : Buffer) (y : Word) :
    decode B (node B q M y x) =
      reprPoly B N (atNode B N M (value B N y) (readJet B N M x)) := by
  simp only [node,canonical_eq B N hq,horner_value B N hq,atNode_eq,Nat.zero_add]

def nodePair (q M : ℕ) (y : Word) (x : Buffer × Buffer) (s : Bool) :=
  node B q M y (if s then x.1 else x.2)

theorem nodePair_eq (x : ℕ → B.K) {V : (PowerSeries B.K)ˣ}
    (hx : ∀ i < M+1, x i = PowerSeries.coeff i V.val) (y : Word)
    (v : (Fin n → ℤ) → ℤ) (i : Newton.Index n × Bool) :
    decode B (nodePair B q M y (pair B q (B.p^(height B N)) M x (Newton.coeff v i.1)) i.2) =
      reprPoly B N (pairAt B N M (value B N y) (unitJet B N M V) v i) := by
  obtain ⟨hf,hg⟩ := pair_eq B N M hq x (Newton.coeff v i.1) hx
  rw [nodePair,node_eq B N M hq,pairAt,FineDigits.Signed.Compress.choose]
  split <;> simp only [hf,hg]

def monNode (q : ℕ) (y z : Word) (c : ℤ) (s : Bool) :=
  let base := if s then (if c < 0 then z else y) else (if c < 0 then y else z)
  canonical B.degree q (pow B q base (c.natAbs.log2+1) c.natAbs)

theorem monNode_eq (y z : Word) (u : (RingAt B N)ˣ)
    (hy : value B N y = u.val) (hz : value B N z = u⁻¹.val)
    (s : ℕ) (v : (Fin n → ℤ) → ℤ) (i : Newton.Index n × Bool) :
    decode B (monNode B q y z ((s:ℤ)*Newton.coeff v i.1) i.2) =
      reprPoly B N (monPair B N u s v i) := by
  simp only [monNode,canonical_eq B N hq,pow_value B N hq _ _ _ Nat.lt_log2_self,
    monPair,FineDigits.Signed.Compress.choose]
  generalize (s:ℤ)*Newton.coeff v i.1 = c
  split_ifs <;> first
    | simp only [hy,hz,← Units.val_pow_eq_pow_val,← zpow_natCast,
        show (c.natAbs:ℤ) = -c by omega,zpow_neg,inv_zpow,inv_inv]
    | simp only [hy,hz,← Units.val_pow_eq_pow_val,← zpow_natCast,
        show (c.natAbs:ℤ) = c by omega,inv_zpow]

end ECSolve.ShortBox.Teich.RAM
