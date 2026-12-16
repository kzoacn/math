import ECSolve.PaperElimination

/-! Construct rational weights without enumerating all residue vectors.
Rows contain the truncated coefficients and the right hand side. -/
namespace ECSolve.ShortBox.Compressed
open Elimination ECSolve.ShortBox.Theta Finset
variable {A m H : ℕ}

def row (H : ℕ) (z : Label A m) : Row (H+1) := (fun j => coeff A z j,1)

def smallFiber (H : ℕ) (z : Label A m) :=
  let s := Fintype.piFinset (fun _ : Fin m => Icc (-(H.sqrt:ℤ)) (H.sqrt:ℤ))
  (s ×ˢ s).filter fun u => normSq u ≤ H ∧ residue A u = z

theorem small_eq (H : ℕ) (z : Label A m) : smallFiber H z = fiber A H z := by
  ext u
  simp only [smallFiber,mem_filter,mem_product,Fintype.mem_piFinset,mem_Icc,fiber,mem_ball]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have le (i : Fin m) := (single_le_sum (f := fun j => (u.1 j)^2 + (u.2 j)^2)
    (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)).trans h.1
  have aux (x : ℤ) (hx : x^2 ≤ H) : -(H.sqrt:ℤ) ≤ x ∧ x ≤ H.sqrt := by
    have ht : x.natAbs ≤ H.sqrt := Nat.le_sqrt.mpr (by
      rw [← sq]
      exact_mod_cast (show (↑x.natAbs:ℤ)^2 ≤ H by simpa using hx))
    omega
  constructor <;> intro i <;> apply aux <;> nlinarith [le i]

@[noinline] def tabulate (H : ℕ) (z : Label A m) : Row (H+1) :=
  let points := smallFiber H z
  ((packed (fun j => ((points.filter fun u => index H u = j).card : ℚ))).1,1)

@[csimp] theorem row_eq_tabulate : @row = @tabulate := by
  funext A m H z
  unfold tabulate
  simp only [cache_eq,small_eq]
  exact Prod.ext (funext fun j => (truncate A H z j).symm) rfl

def convolve (H : ℕ) (c : Answer (H+1)) : Row (H+1) →ₗ[ℚ] Row (H+1) where
  toFun r := (fun j => ∑ p ∈ antidiagonal j.val,
    c ⟨min p.1 H,by omega⟩ * r.1 ⟨min p.2 H,by omega⟩,r.2)
  map_add' x y := by
    apply Prod.ext
    · funext j; simp [mul_add,sum_add_distrib]
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · funext j
      simp only [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · rfl

@[noinline] def multiply (H : ℕ) (a : Label A 1) :=
  convolve H (row H a).1

theorem multiply_row (z : Label A (m+1)) :
    multiply H (headLabel z) (row H (tailLabel z)) = row H z := by
  apply Prod.ext
  · funext j
    simp only [multiply,convolve,LinearMap.coe_mk,AddHom.coe_mk,row]
    rw [convolution z]
    refine sum_congr rfl fun p hp => ?_
    have he := mem_antidiagonal.mp hp
    rw [min_eq_left (by omega : p.1 ≤ H),min_eq_left (by omega : p.2 ≤ H)]
  · rfl

def heads (A : ℕ) : List (Label A 1) :=
  List.ofFn fun i : Fin (A^2+1) => fun _ => (i.val : ZMod (A^2+1))

theorem heads_mem (z : Label A 1) : z ∈ heads A := by
  apply List.mem_ofFn.mpr
  refine ⟨⟨(z 0).val,(z 0).val_lt⟩,?_⟩
  funext i
  rw [Subsingleton.elim i 0]
  exact ZMod.natCast_zmod_val (z 0)

def grow (A : ℕ) (xs : List (Row (H+1))) :=
  (heads A).flatMap fun a => xs.map (multiply H a)

def Equivalent (A m H : ℕ) (xs : List (Row (H+1))) :=
  ∀ L : Row (H+1) →ₗ[ℚ] ℚ, vanish L xs ↔ ∀ z : Label A m, L (row H z) = 0

theorem grow_eq {xs : List (Row (H+1))} (h : Equivalent A m H xs) :
    Equivalent A (m+1) H (grow A xs) := by
  intro L
  constructor
  · intro hv z
    rw [← multiply_row]
    apply (h (L.comp (multiply H (headLabel z)))).mp _ (tailLabel z)
    intro r hr
    exact hv _ (List.mem_flatMap.mpr ⟨_,heads_mem _,List.mem_map.mpr ⟨_,hr,rfl⟩⟩)
  · intro hv r hr
    obtain ⟨a,_,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    refine (h (L.comp (multiply H a))).mpr ?_ x hx
    intro z
    let b : Label A (m+1) := Fin.cons (a 0) z
    have ha : headLabel b = a := by funext i; rw [Subsingleton.elim i 0]; rfl
    have he := multiply_row (H := H) b
    rw [ha] at he
    change L (multiply H a (row H (tailLabel b))) = _
    rw [he,hv]

theorem consistent {xs : List (Row (H+1))} (h : Equivalent A (m+1) H xs)
    (hh : cutoff A (m+1) ≤ H) :
    Result (List.finRange (H+1)) xs := by
  obtain ⟨c,hc⟩ := common_weights A m
  let x : Answer (H+1) := fun j => if hj : j.val < cutoff A (m+1)+1 then c ⟨j.val,hj⟩ else 0
  refine result _ _ x ((h (eval x)).mpr ?_) (fun _ _ j hj => (hj (List.mem_finRange j)).elim)
  intro z
  change (∑ i, x i * coeff A z i) - 1 = 0
  rw [sub_eq_zero,← hc z]
  let emb : Fin (cutoff A (m+1)+1) → Fin (H+1) := fun i => ⟨i,by omega⟩
  symm
  refine Fintype.sum_of_injective emb (fun i j he => Fin.ext (congrArg (Fin.val (n := H+1)) he)) _ _ ?_ ?_
  · intro j hj
    have hn : ¬ j.val < cutoff A (m+1)+1 := fun he => hj ⟨⟨j,he⟩,rfl⟩
    unfold x; rw [dite_eq_right hn,zero_mul]
  · intro i
    unfold x emb; rw [dite_eq_left i.isLt]

def system (A H : ℕ) : ℕ → List (Row (H+1))
  | 0 => (heads A).map (row H)
  | n+1 => grow A (eliminate (List.finRange _) (system A H n)).1

theorem system_spec (n : ℕ) (hh : cutoff A (n+1) ≤ H) :
    Equivalent A (n+1) H (system A H n) ∧ (system A H n).length ≤ (A^2+1)*(H+1) := by
  induction n with
  | zero =>
    constructor
    · intro L
      rw [system]
      exact ⟨fun h z => h _ (List.mem_map.mpr ⟨z,heads_mem _,rfl⟩),
        fun h r hr => by obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr; exact h z⟩
    · simp only [system,heads,List.length_map,List.length_ofFn]
      exact Nat.le_mul_of_pos_right _ (by omega)
  | succ n ih =>
    have hle : cutoff A (n+1) ≤ H := by
      refine le_trans ?_ hh
      unfold cutoff
      gcongr
      omega
    obtain ⟨he,_⟩ := ih hle
    have h := consistent he hle
    rw [system]
    constructor
    · exact grow_eq (fun L => (h.equiv L).trans (he L))
    · simp only [grow,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate,
        smul_eq_mul,heads,List.length_ofFn]
      exact Nat.mul_le_mul_left _ (h.count.trans_eq List.length_finRange)

@[inline] abbrev weights (A n : ℕ) : Answer (cutoff A (n+1)+1) :=
  (eliminate (List.finRange _) (system A (cutoff A (n+1)) n)).2

theorem weights_correct (A n : ℕ) (z : Label A (n+1)) :
    ∑ j, weights A n j * coeff A z j = 1 := by
  have h := (system_spec (A := A) n le_rfl).1
  exact sub_eq_zero.mp ((h _).mp (consistent h le_rfl).solves z)

end ECSolve.ShortBox.Compressed
