import ECSolve.PrimaryField
import ECIdentity.Search

/-!
# Recombining recovered periods and least representatives

The inputs to CRT are the actual projected periods. Their product is the
exact base order, including when either period is one. Binary programs
for the Bezout coefficients and signed remainder evaluate the displayed
formula on all inputs.
-/

namespace ECSolve.Primary

open ECIdentity.Search ECSolve.TraceCRT.BinaryPT

abbrev Answer := ℕ × Option ℕ

def crt (s t i j : ℕ) : ℕ :=
  (((s:ℤ) * s.gcdA t * j + (t:ℤ) * s.gcdB t * i) % ((s*t:ℕ):ℤ)).toNat

theorem crt_eq {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (co : s.Coprime t) (i j : ℕ) :
    crt s t i j = (Nat.chineseRemainder co i j).val := by
  unfold Nat.chineseRemainder Nat.chineseRemainder'
  rw [dif_neg hs.ne',dif_neg ht.ne',Subtype.coe_mk,Nat.xgcd_val]
  simp only [co.gcd_eq_one,co.lcm_eq_mul,Int.natCast_one,Int.ediv_one,crt]

def merge (x y : Answer) : Answer :=
  (x.1*y.1,x.2.bind fun i => y.2.map fun j => crt x.1 y.1 i j)

theorem merge_spec (x y : Answer) (hx : 0 < x.1) (hy : 0 < y.1) (co : x.1.Coprime y.1) :
    Merge x.1 y.1 x.2 y.2 (merge x y).2 := by
  unfold merge
  cases ex : x.2 with
  | none => exact .leftMiss _
  | some i =>
    cases ey : y.2 with
    | none => exact .rightMiss _
    | some j =>
      simp only [Option.bind_some,Option.map_some,crt_eq hx hy co]
      exact .both (Nat.chineseRemainder_lt_mul co i j hx.ne' hy.ne')
        (Nat.chineseRemainder co i j).property.1 (Nat.chineseRemainder co i j).property.2

section Group

variable {G : Type*} [AddCommGroup G] {P Q : G} {m n a b c : ℕ} {x y z : Answer}

def Correct (P Q : G) (x : Answer) : Prop := x.1 = addOrderOf P ∧ Valid P Q x.2

theorem Correct.unique (hx : Correct P Q x) (hy : Correct P Q y) : x = y :=
  Prod.ext (hx.1.trans hy.1.symm) (hx.2.unique hy.2)

theorem merge_correct (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n)
    (hp : (m*n) • P = 0) (hx : Correct (n • P) (n • Q) x)
    (hy : Correct (m • P) (m • Q) y) : Correct P Q (merge x y) := by
  obtain ⟨hd,he,hco,ho⟩ := projected_periods co hp
  rw [← hx.1,← hy.1] at hco ho
  have hr := merge_spec x y (by rw [hx.1];exact Nat.pos_of_dvd_of_pos hd hm)
    (by rw [hy.1];exact Nat.pos_of_dvd_of_pos he hn) hco
  rw [hx.1,hy.1] at hr
  exact ⟨ho.symm,merge_valid co hp hx.2 hy.2 hr⟩

theorem merge_three (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : Nat.Coprime a b)
    (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) (hp : (a*b*c) • P = 0)
    (hx : Correct ((b*c) • P) ((b*c) • Q) x) (hy : Correct ((a*c) • P) ((a*c) • Q) y)
    (hz : Correct ((a*b) • P) ((a*b) • Q) z) : Correct P Q (merge (merge x y) z) := by
  apply merge_correct (Nat.mul_pos ha hb) hc (hac.mul_left hbc) hp _ hz
  rw [mul_smul b c,mul_smul b c] at hx
  rw [mul_smul a c,mul_smul a c] at hy
  exact merge_correct ha hb hab (by rw [← mul_smul,hp]) hx hy

end Group

namespace Program

variable {I : Type} {X : I → Tree} {s t a b : I → ℕ} {x y : I → Answer}

theorem crt (hs : P X s) (ht : P X t) (ha : P X a) (hb : P X b) :
    P X (fun i => Primary.crt (s i) (t i) (a i) (b i)) :=
  let u := (hs.intCast.imul (hs.gcdA ht)).imul hb.intCast
  let v := (ht.intCast.imul (hs.gcdB ht)).imul ha.intCast
  ((u.iadd v).imod (hs.nmul ht).intCast).itoNat

theorem merge (hx : P X x) (hy : P X y) : P X (fun i => Primary.merge (x i) (y i)) := by
  refine (hx.fst.nmul hy.fst).pair (hx.snd.optionBind ?_)
  intro J Y σ s a ha
  apply (hy.snd.pull s).optionMap
  intro L Z τ t b hb
  exact crt (hx.fst.pull (s.trans t)) (hy.fst.pull (s.trans t)) (ha.pull t) hb

end Program
end ECSolve.Primary
