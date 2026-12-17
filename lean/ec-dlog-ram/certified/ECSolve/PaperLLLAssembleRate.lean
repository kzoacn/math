import ECSolve.PaperLLLAssemble

/-! Coefficient and cost bounds for assembly from affine forms. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication Integral FineDigits PaperRate TraceCRT.BinaryPT
variable {d n H K : ℕ}

structure Aff.Height (u : Aff d) (H : ℕ) : Prop where
  linear : ∀ i, RatBound (u.a i) H
  constant : RatBound u.b H

namespace Aff.Height
variable {u v : Aff d}

theorem mono (hu : u.Height H) (hk : H ≤ K) : u.Height K :=
  ⟨fun i => (hu.linear i).mono hk,hu.constant.mono hk⟩

theorem const {c : ℚ} (hc : RatBound c H) : (Aff.const (d := d) c).Height H :=
  ⟨fun _ => LLL.rb_zero _,hc⟩

theorem coord (i : Fin d) : (Aff.coord i).Height 0 := by
  refine ⟨fun j => ?_,LLL.rb_zero _⟩
  unfold Aff.coord
  dsimp only
  split <;> constructor <;> decide

theorem add (hu : u.Height H) (hv : v.Height K) : (u.add v).Height (H+K+1) :=
  ⟨fun i => (hu.linear i).add (hv.linear i),hu.constant.add hv.constant⟩

theorem scale (hu : u.Height H) {c : ℚ} (hc : RatBound c K) : (u.scale c).Height (K+H) :=
  ⟨fun i => hc.mul (hu.linear i),hc.mul hu.constant⟩

theorem sum {f : Fin n → Aff d} (hf : ∀ i, (f i).Height H) :
    (Aff.sum f).Height ((H+1)*n) :=
  ⟨fun j => LLL.rb_sum _ fun i => (hf i).linear j,LLL.rb_sum _ fun i => (hf i).constant⟩
end Aff.Height

structure Quad.Height (P : Quad d) (H : ℕ) : Prop where
  form : ∀ i j, RatBound (P.A i j) H
  linear : ∀ i, RatBound (P.b i) H
  constant : RatBound P.c H

namespace Quad.Height
variable {P Q : Quad d}

theorem mono (hp : P.Height H) (hk : H ≤ K) : P.Height K :=
  ⟨fun i j => (hp.form i j).mono hk,fun i => (hp.linear i).mono hk,hp.constant.mono hk⟩

theorem affine {u : Aff d} (hu : u.Height H) : (Quad.affine u).Height H :=
  ⟨fun _ _ => LLL.rb_zero _,hu.linear,hu.constant⟩

theorem product {u v : Aff d} (hu : u.Height H) (hv : v.Height K) :
    (Quad.product u v).Height (H+K+(K+H)+1) :=
  ⟨fun i j => ((hu.linear i).mul (hv.linear j)).mono (by omega),
   fun i => (hu.constant.mul (hv.linear i)).add (hv.constant.mul (hu.linear i)),
   (hu.constant.mul hv.constant).mono (by omega)⟩

theorem add (hp : P.Height H) (hq : Q.Height K) : (P.add Q).Height (H+K+1) :=
  ⟨fun i j => (hp.form i j).add (hq.form i j),
    fun i => (hp.linear i).add (hq.linear i),hp.constant.add hq.constant⟩

theorem scale (hp : P.Height H) {c : ℚ} (hc : RatBound c K) : (P.scale c).Height (K+H) :=
  ⟨fun i j => hc.mul (hp.form i j),fun i => hc.mul (hp.linear i),hc.mul hp.constant⟩

theorem sum {f : Fin n → Quad d} (hf : ∀ i, (f i).Height H) :
    (Quad.sum f).Height ((H+1)*n) :=
  ⟨fun j k => LLL.rb_sum _ fun i => (hf i).form j k,
    fun j => LLL.rb_sum _ fun i => (hf i).linear j,LLL.rb_sum _ fun i => (hf i).constant⟩

theorem symm (hp : P.Height H) : P.symm.Height (H+H+1+1) :=
  ⟨fun i j => LLL.rb_half ((hp.form i j).add (hp.form j i)),
    fun i => (hp.linear i).mono (by omega),hp.constant.mono (by omega)⟩
end Quad.Height

namespace Squares
variable (S : Squares d n) (Q : Quad d)

structure Height (H : ℕ) : Prop where
  weight : ∀ i, RatBound (S.weight i) H
  form : ∀ i, (S.form i).Height H

def heightBound (n H K : ℕ) := (H+(H+H+(H+H)+1)+1)*n + (K+K+1+1)

theorem source (h : S.Height H) (hq : Q.Height K) :
    (S.assemble Q).Source (heightBound n H K) := by
  have hp : S.polynomial.Height ((H+(H+H+(H+H)+1)+1)*n) :=
    Quad.Height.sum fun i => (Quad.Height.product (h.form i) (h.form i)).scale (h.weight i)
  have hg := hp.mono (show _ ≤ heightBound n H K from Nat.le_add_right _ _)
  have hf := hq.symm.mono (show _ ≤ heightBound n H K from Nat.le_add_left _ _)
  exact ⟨hg.form,hg.linear,hf.form,hf.linear⟩

def assemblyCharge (d n : ℕ) := 20*(d+1)^2*(n+1)
def charge (t : ℕ) := assemblyCharge d n + (S.assemble Q).charge t

theorem evaluate_low {h l m N : ℕ → ℕ → ℕ} (hh : Low h) (hl : Low l)
    (hm : Low m) (hN : Low N) (k : ℕ) :
    ∃ c, ∀ p a, 1 < a → ∀ {r s : ℕ}, r ≤ k * ceilSqrt a → s ≤ N p a →
      ∀ (Y : Squares r s) (P : Quad r) (t : ℕ),
      (∀ i, 0 ≤ Y.weight i) →
      (Summable fun x : BinaryEC.Duplication.Lattice r => ‖decay (Y.energy (embed x))‖) →
      Y.Height (h p a) → P.Height (l p a) → t ≤ m p a →
      ‖toC (Y.evaluate P t) - Y.value P‖ ≤ 1/(2:ℝ)^t ∧
      Y.charge P t ≤ overhead c a := by
  have he : Low (fun p a => heightBound (N p a) (h p a) (l p a)) := by
    have h1 := hh.add hh
    exact (((hh.add ((h1.add h1).add (Low.const 1))).add (Low.const 1)).mul hN).add
      (((hl.add hl).add (Low.const 1)).add (Low.const 1))
  have hd : Low (fun _ a => k*ceilSqrt a) :=
    (Low.exp (f := fun _ a => k*ceilSqrt a) (k := k) (fun _ _ _ => le_rfl)).mono
      fun _ _ _ => Nat.lt_two_pow_self.le
  have hb : Low (fun p a => assemblyCharge (k*ceilSqrt a) (N p a)) :=
    ((Low.const 20).mul ((hd.add (Low.const 1)).pow 2)).mul (hN.add (Low.const 1))
  obtain ⟨b,hb'⟩ := PolyInput.evaluate_low he hm k
  have ho : Low (fun _ a => overhead b a) := ⟨b,fun _ _ _ => le_rfl⟩
  obtain ⟨c,hc⟩ := hb.add ho
  refine ⟨c,fun p a ha r s hr hs Y P t hw ht hy hp hprec =>
    ⟨Y.evaluate_error P t hw ht,?_⟩⟩
  have hx := Y.source P hy hp
  have hle : heightBound s (h p a) (l p a) ≤ heightBound (N p a) (h p a) (l p a) := by
    unfold heightBound
    gcongr
  have hu : (Y.assemble P).Source (heightBound (N p a) (h p a) (l p a)) :=
    ⟨fun i j => (hx.form i j).mono hle,fun i => (hx.linear i).mono hle,
     fun i j => (hx.phase i j).mono hle,fun i => (hx.frequency i).mono hle⟩
  refine le_trans (Nat.add_le_add ?_ (hb' p a ha hr _ t (Y.positive P ht)
    P.symm_eq (Y.nonneg P hw) hu hprec).2) (hc p a ha)
  unfold assemblyCharge
  gcongr
end Squares
end ECSolve.Gaussian.Gram.RatForm
