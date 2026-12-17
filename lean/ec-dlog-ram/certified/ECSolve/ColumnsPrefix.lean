import ECSolve.Columns
import ECSolve.Search
import ECIdentity.Edge

/-!
# Prefix sums on a changed lattice

The edge quotients are split in the target field. An odd annihilator
allows intermediate indices to map to the origin. All prefix endpoints
below the radix power use the same separated columns, integer forms
and external units in the list of edge factors.
-/

noncomputable section
namespace ECSolve.Columns

open ECIdentity ECIdentity.Digits ECIdentity.Pullback Finset

attribute [local instance] Pullback.colOrder

variable {A K G : Type*} [AddCommGroup A] [Field K] [AddCommGroup G]
    {B d m : ℕ} {hd : 0 < d} {w : Word B d} {u : A}

def values (F : Frame A K) {t : Col d → A} (b : Bases F.W t) (hd : 0 < d)
    (hr : t (first hd) = F.e) : Edge.Values K d where
  W := (frame F b hr).W
  C := (frame F b hr).C
  c := b.value

theorem values_eq (F : Frame A K) {t : Col d → A} (b : Bases F.W t) (hd : 0 < d)
    (hr : t (first hd) = F.e) :
    values F b hd hr = Edge.targetValues b hd 0 (fun n => (F.curve.preΨ' n).coeff) := rfl

theorem edge_eq (F : Frame A K) (hB : Odd B)
    {h : Col d → ℕ} (hr : h (first hd) = 0) (b : Bases F.W (shifted B hd F.e u h))
    {v : Forms B d} (hv : Edge.RepresentsAll hd h w v)
    {j : ℕ} (hj : j < (schedule w).length) (z : Word B d) :
    Edge.listed (values F b hd (shifted_first _ _ _ hr)) w j v 0 z =
      shortTerm w F.W F.C F.e (number z • F.e - u) j := by
  have hr' := shifted_first B F.e u hr
  have he := affineTerm_pullback b (canonical_pullback b)
    (show F.W (shifted B hd F.e u h (first hd)) = 1 by rw [hr', F.one])
    0 (fun n => (F.curve.preΨ' n).coeff) (C := F.C)
    (fun _ _ _ => by rw [hr']; rfl) hB w v z hj
  rw [Edge.listed_original]
  exact he.symm.trans (affineTerm_eq hv F.e u F.W F.C z hj)

section Scan

variable (F : Frame A K) [DecidableEq K]
    (reg : F.Regular) (sp : F.Spans) (long : Long F.base)

theorem mass_eq (w : Word B d) (hB : Odd B) (hm : Odd m) {V : A}
    (hk : m • F.hom reg sp long V = 0) :
    F.mass (endpoint w) (schedule w).length V =
      ∑ j ∈ range (schedule w).length, shortTerm w F.W F.C F.e V j := by
  rw [Frame.mass, Telescope.weighted]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  have he : endpoint w (j+1) - endpoint w j = weight B (piece w j) := by
    rw [endpoint_succ h, Nat.add_sub_cancel_left]
  rw [he, weight, F.split reg sp long hm hk (piece_bound h).2.1 hB]
  rfl

theorem scan_prefix (hB : Odd B) (hm : Odd m) (hP : m • F.base = 0)
    (hu : m • F.hom reg sp long u = 0)
    {h : Col d → ℕ} (hr : h (first hd) = 0) (b : Bases F.W (shifted B hd F.e u h))
    {v : Forms B d} (hv : Edge.RepresentsAll hd h w v) {N : ℕ} (hN : N < B^d) :
    ∑ i ∈ range N, F.scan (endpoint w) (schedule w).length u i =
      Edge.prefixList (values F b hd (shifted_first _ _ _ hr)) w v 0 (digits B d N hN) := by
  have he : F.hom reg sp long F.e = F.base := F.base_point reg
  have hk (i : ℕ) : m • F.hom reg sp long (i • F.e - u) = 0 := by
    rw [map_sub, map_nsmul, he, smul_sub, smul_comm, hP, hu, smul_zero, sub_zero]
  rw [prefix_sum hN, Edge.prefixList]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Frame.scan, mass_eq F reg sp long w hB hm (hk _), sum_range]
  exact sum_congr rfl fun j _ => (edge_eq F hB hr b hv j.isLt z).symm

end Scan

/-- One list of columns and forms suffices for all endpoints below the radix power. -/
structure Plan (F : Frame A K) (π : A →+ G) (u : A) (hd : 0 < d) (w : Word B d) where
  h : Col d → ℕ
  first_zero : h (first hd) = 0
  bound : ∀ i, h i ≤ 6*d+2
  separated : Separated univ (π ∘ shifted B hd F.e u h)
  b : Bases F.W (shifted B hd F.e u h)
  v : Forms B d
  represents : Edge.RepresentsAll hd h w v

theorem has_plan (F : Frame A K) (π : A →+ G) (hk : ∀ a, F.W a = 0 ↔ π a = 0)
    (u : A) (hd : 0 < d) (w : Word B d) (hp : 12*d+6 < addOrderOf (π F.e)) :
    Nonempty (Plan F π u hd w) := by
  obtain ⟨h,hr,hh,hs,_,hrepr⟩ := digit_system hd w (π F.e) (π u) hp
  have hs' : Separated univ (π ∘ shifted B hd F.e u h) := by
    rw [shifted_map]
    exact hs
  have hv (a c : ℕ) : ∃ v : Word B d → Col d → ℤ, Admissible w a c → Represents hd h a c v := by
    by_cases ha : Admissible w a c
    · obtain ⟨v,hv⟩ := hrepr a c ha
      exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun ha' => (ha ha').elim⟩
  choose v hv using hv
  exact ⟨⟨h,hr,hh,hs',bases F π hk hs',v,hv⟩⟩

/-- Both the radix power and an odd annihilator are odd. The extra endpoint
needed by the positive interval query still has a digit word. -/
theorem next_lt (hB : Odd B) (hm : Odd m) (hsize : m < B^d) : m+1 < B^d := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := (show Odd (B^d) from hB.pow)
  omega

/-- On a sum type the concrete equality decision and the one supplied by the
lexicographic order need not be definitionally equal. -/
theorem axis_col (i : Col d) :
    Uniqueness.axis i = @Uniqueness.axis _ (Pullback.colOrder d).toDecidableEq i :=
  congrArg (fun eq : DecidableEq (Col d) => @Uniqueness.axis _ eq i) (Subsingleton.elim _ _)

namespace Plan

variable {F : Frame A K} {π : A →+ G} (p : Plan F π u hd w)

def t := shifted B hd F.e u p.h

theorem anchor : p.t (first hd) = F.e := shifted_first _ _ _ p.first_zero

def net := frame F p.b p.anchor

def data := values F p.b hd p.anchor

def pre (N : ℕ) := if hN : N < B^d then
    Edge.prefixList p.data w p.v 0 (digits B d N hN)
  else 0

theorem pre_eq {N : ℕ} (hN : N < B^d) :
    p.pre N = Edge.prefixList p.data w p.v 0 (digits B d N hN) := dif_pos hN

theorem e_eq : p.net.e = Uniqueness.axis (first hd) := by
  rw [axis_col]
  exact Columns.e_eq F p.b p.anchor

theorem one (i : Col d) : p.net.W (Uniqueness.axis i) = 1 := by
  rw [axis_col]
  exact single_axis F p.b p.anchor i

theorem two_axes {i j : Col d} (hij : i ≠ j) :
    p.net.W (Uniqueness.axis i + Uniqueness.axis j) = 1 := by
  rw [axis_col, axis_col]
  exact pair_axis F p.b p.anchor hij

theorem abscissa (i : Col d) : p.net.X (Uniqueness.axis i) = F.x (p.t i) := by
  rw [axis_col]
  exact Columns.abscissa F p.b p.anchor i

theorem ordinate (i : Col d) : p.net.Y (Uniqueness.axis i) = F.a * F.y (p.t i) := by
  rw [axis_col]
  exact Columns.ordinate F p.b p.anchor i

theorem mark {i : Col d} (hi : i ≠ first hd) :
    p.net.Mark (Uniqueness.axis i) (F.x (p.t i)) (F.y (p.t i)) :=
  by rw [axis_col]; exact Columns.mark F p.b p.anchor hi

theorem killed (hP : m • π F.e = 0) (hu : m • π u = 0) (i : Col d) :
    m • π (p.t i) = 0 := by
  have he := congrFun (shifted_map π B hd F.e u p.h) i
  change π (p.t i) = _ at he
  rw [he]
  exact columns_killed hP hu _ _ _

theorem x_injective (hk : ∀ a, F.W a = 0 ↔ π a = 0) :
    Function.Injective (fun i => F.x (p.t i)) :=
  Columns.x_injective F π hk p.separated

theorem x_nonzero (hk : ∀ a, F.W a = 0 ↔ π a = 0) {i : Col d} (hi : i ≠ first hd) :
    F.x (p.t i) ≠ 0 :=
  Columns.x_nonzero F π hk p.separated p.anchor hi

theorem derivative (hk : ∀ a, F.W a = 0 ↔ π a = 0)
    (hm : Odd m) (hP : m • π F.e = 0) (hu : m • π u = 0) (i : Col d) :
    2 * F.y (p.t i) + F.r * F.x (p.t i) + F.a ≠ 0 :=
  derivative_of_odd F π hk p.separated hm (p.killed hP hu) i

variable [DecidableEq K] (reg : F.Regular) (sp : F.Spans) (long : Long F.base)

theorem point_axis (i : Col d) :
    p.net.hom (regular F p.b p.anchor reg) (spans F p.b p.anchor) long (Uniqueness.axis i) =
      F.hom reg sp long (p.t i) := by
  rw [axis_col]
  exact hom_axis F p.b p.anchor reg sp long i

theorem pre_scan (hB : Odd B) (hm : Odd m) (hP : m • F.base = 0)
    (hu : m • F.hom reg sp long u = 0) {N : ℕ} (hN : N < B^d) :
    p.pre N = ∑ i ∈ range N, F.scan (endpoint w) (schedule w).length u i := by
  rw [p.pre_eq hN]
  exact (scan_prefix F reg sp long hB hm hP hu p.first_zero p.b p.represents hN).symm

theorem interval (hB : Odd B) (hm : Odd m) (hP : m • F.base = 0)
    (hu : m • F.hom reg sp long u = 0) {L N : ℕ} (hL : L ≤ N) (hN : N < B^d) :
    ∑ i ∈ Ico L N, F.scan (endpoint w) (schedule w).length u i = p.pre N - p.pre L := by
  rw [sum_Ico_eq_sub _ hL, p.pre_scan reg sp long hB hm hP hu hN,
    p.pre_scan reg sp long hB hm hP hu (hL.trans_lt hN)]

end Plan

end ECSolve.Columns
