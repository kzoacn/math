import ECSolve.PaperSphereCRTSize
namespace ECSolve.FineDigits.SphereCRT
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {A g m Y d a : ℕ}

variable {n a A m D g r p : ℕ → ℕ → ℕ}

theorem low_cutoff (ha : Low A) (hm : Low m) :
    Low (fun i q => cutoff (A i q) (m i q)) :=
  (((Low.const 4).mul hm).mul (((ha.pow 2).add (Low.const 1)).pow 2)).mono fun _ _ _ =>
    Nat.div_le_self _ _

theorem low_rad (ha : Low A) (hm : Low m) (hd : Low D) :
    Low (fun i q => rad (A i q) (m i q) (Signed.radius (A i q) (m i q) (D i q))) :=
  ((low_cutoff ha hm).add (low_radius ha hm hd)).mono fun _ _ _ =>
    max_le ((Nat.sqrt_le_self _).trans (Nat.le_add_right ..))
      ((Nat.sqrt_le_self _).trans (Nat.le_add_left ..))

theorem low_size (ha : Low A) (hm : Low m) :
    Low (fun i q => WeightBounds.bits (cutoff (A i q) (m i q)) (m i q)) := by
  have h := low_cutoff ha hm
  have x := h.add (Low.const 1)
  have b := (((Low.const 2).mul h).add (Low.const 1)).mul hm
  have t := b.add b
  exact (x.add t).add ((x.add (x.add (t.add t))).mul x)

theorem low_lift (ha : Low A) (hm : Low m) (hg : Low g) :
    Low (fun i q => RAM.liftBits (A i q) (m i q) (g i q)) :=
  (((low_size ha hm).mul ((low_cutoff ha hm).add (Low.const 1))).mul hg).add
    (((ha.pow 2).add (Low.const 1)).mul (hg.mul hm))

theorem low_dim (ha : Low a) (hm : Low m) (hg : Low g) :
    Low (fun i q => RAM.dimCount (a i q) (axes (a i q) (m i q) (2*g i q))) := by
  have h : Low (fun i q => 3*a i q-1) :=
    ((Low.const 3).mul ha).mono fun _ _ _ => Nat.sub_le _ _
  have t := ((Low.const 3).add ((Low.const 3).mul h)).add ((Low.const 2).mul (h.pow 2))
  have x := ha.add ((((Low.const 2).mul hg).mul ((Low.const 2).mul hm)).add hm)
  exact ((Low.const 1).add ((Low.const 1).add t)).mul
    (((Low.const 1).add (x.add (x.mul x))).mul (Low.const 2))

theorem low_exp (hn : Low n) (hw : Low a) (ha : Low A) (hm : Low m) (hd : Low D) (hg : Low g) :
    Low (fun i q => exponentLimit (n i q) (a i q) (A i q) (m i q) (D i q) (g i q)) := by
  have hl : Low (fun i q => Signed.Compress.limit (n i q) (A i q) (m i q) (D i q)) :=
    (hn.add (low_rad ha hm hd)).mono fun _ _ _ =>
      max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  refine ((low_dim hw hm hg).mul ((Low.const 2).mul ((hl.pow 2).add (Low.const 2)))).mono ?_
  intro i q _
  unfold exponentLimit massBound Newton.limit
  rw [← Fintype.card_congr (RAM.addresses _ _),Fintype.card_fin]

theorem low_bits (hn : Low n) (hw : Low a) (ha : Low A) (hm : Low m) (hd : Low D)
    (hg : Low g) (hr : Low r) (hp : Low p) :
    Low (fun i q => bits (n i q) (a i q) (A i q) (m i q) (D i q) (g i q) (r i q) (p i q)) := by
  have h := (Low.const 2).mul hg
  have hc := (low_size ha hm).mul ((low_cutoff ha hm).add (Low.const 2))
  have hb := (hp.add (Low.const 1)).mul ((hr.mul (low_lift ha hm h)).add (Low.const 1))
  exact (((Low.const 2).mul ((low_rad ha hm hd).add (Low.const 1))).mul
    ((((Low.const 2).mul h).add (Low.const 1)).mul hm)).add
    ((hc.mul h).add ((hn.mul hw).add ((hr.add hb).mul (low_exp hn hw ha hm hd hg))))


def cap (n a A m D g r p : ℕ) :=
  let E := exponentLimit n a A m D g
  let T := bits n a A m D g r p
  let Z := Scalar.scanLimit (E*(r-1)) T
  E + E*(r-1) + T + precBits A m g r p + heightCap A m g r +
    RAM.dimCount a (axes a m (2*g)) + (Z+1)^3

theorem low_cap (hn : Low n) (hw : Low a) (ha : Low A) (hm : Low m) (hd : Low D)
    (hg : Low g) (hr : Low r) (hp : Low p) :
    Low (fun i q => cap (n i q) (a i q) (A i q) (m i q) (D i q) (g i q) (r i q) (p i q)) := by
  have he := low_exp hn hw ha hm hd hg
  have ht := low_bits hn hw ha hm hd hg hr hp
  have hh := hr.mul (low_lift ha hm ((Low.const 2).mul hg))
  have hb := (hp.add (Low.const 1)).mul (hh.add (Low.const 1))
  have hx := he.mul (hr.mono (g:=fun i q => r i q - 1) fun _ _ _ => Nat.sub_le ..)
  have hv := ((hx.add (Low.const 1)).add (Low.const 1)).add (ht.add (Low.const 4))
  have hc : ∀ {f}, Low f → Low (fun i q => Nat.clog 2 (f i q)) :=
    fun {_} h => h.mono fun _ _ _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hz := ((Low.const 16).mul hv).mul ((Low.const 1).add (hc hv))
  exact (((((he.add hx).add ht).add hb).add hh).add (low_dim hw hm hg)).add ((hz.add (Low.const 1)).pow 3)

private abbrev Params := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private def param (k : ℕ) (f : Params → ℕ) (i q : ℕ) :=
  min (f ((Encodable.decode i).getD default)) (overhead k q)
private theorem param_low (k : ℕ) (f : Params → ℕ) : Low (param k f) :=
  ⟨k,fun _ _ _ => min_le_right _ _⟩

theorem cap_uniform (k : ℕ) :
    ∃ j, ∀ {q n a A m D g r p : ℕ}, 1 < q →
      n ≤ overhead k q → a ≤ overhead k q → A ≤ overhead k q → m ≤ overhead k q →
      D ≤ overhead k q → g ≤ overhead k q → r ≤ overhead k q → p ≤ overhead k q →
      cap n a A m D g r p ≤ overhead j q := by
  obtain ⟨j,hj⟩ := low_cap (param_low k (·.1)) (param_low k (·.2.1))
    (param_low k (·.2.2.1)) (param_low k (·.2.2.2.1)) (param_low k (·.2.2.2.2.1))
    (param_low k (·.2.2.2.2.2.1)) (param_low k (·.2.2.2.2.2.2.1))
    (param_low k (·.2.2.2.2.2.2.2))
  refine ⟨j,?_⟩
  intro q n a A m D g r p hq hn ha hA hm hD hg hr hp
  have h := hj (Encodable.encode (n,a,A,m,D,g,r,p)) q hq
  simpa only [param,Encodable.encodek,Option.getD_some,min_eq_left hn,min_eq_left ha,
    min_eq_left hA,min_eq_left hm,min_eq_left hD,min_eq_left hg,min_eq_left hr,min_eq_left hp] using h

end ECSolve.FineDigits.SphereCRT
