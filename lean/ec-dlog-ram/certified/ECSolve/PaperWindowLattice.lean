import ECSolve.PaperWindowTables

noncomputable section
namespace ECSolve.ShortBox.Window
open Finset Lifted Damping ECIdentity.ShortWindow
variable {m n d : ℕ}

def limit (m e : ℕ) := m*(2^e)^2

def axes (t : Tree m n) (e w : ℕ) : Fin (count n + 1) → Damping.Axis :=
  Fin.cons ⟨limit m w+1,by omega,fun _ => 1⟩ (fun i => (tables t e i).axis)

abbrev Variables (m n : ℕ) := Vec m × Trail m n

def indices (t : Tree m n) (e : ℕ) (y : Vec m → Vec m) (p : Variables m n) :
    Fin (count n + 1) → ℕ :=
  Fin.cons (∑ i, p.1 i ^ 2).toNat (arguments t e (y p.1) p.2)

theorem domain_value (t : Tree (d+d) n) (e w : ℕ) (y : Vec (d+d) → Vec (d+d))
    (p : Variables (d+d) n) :
    Damping.value (axes t e w) (indices t e y p) =
      if p.1 ∈ Endpoint.domain d w then value t e (y p.1) p.2 else 0 := by
  rw [Damping.value,Fin.prod_univ_succ,tables_eq]
  simp only [Endpoint.mem_domain]
  simp only [axes,indices,Fin.cons_zero,Fin.cons_succ,Damping.value]
  rw [Axis.target]
  have hc : ((limit (d+d) w):ℤ) = ((d+d:ℕ):ℤ)*width w^2 := by simp [limit,width]
  simp only
  split_ifs <;> first | omega | simp

theorem lattice (t : Tree (d+d) n) (e w : ℕ) (y : Vec (d+d) → Vec (d+d))
    (f : Vec (d+d) → ℂ) :
    exactSum (axes t e w) (indices t e y) (fun p => f p.1) =
      ∑ v ∈ Endpoint.domain d w, (∑ z ∈ support t e (y v), value t e (y v) z) * f v := by
  let S := (Endpoint.domain d w).sigma fun v => support t e (y v)
  let proj := fun q : Σ _ : Vec (d+d), Trail (d+d) n => (q.1,q.2)
  have hi : Function.Injective proj := by
    rintro ⟨a,b⟩ ⟨c,j⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  unfold exactSum
  rw [tsum_eq_sum (s := S.image proj),sum_image hi.injOn]
  · unfold S
    rw [sum_sigma]
    refine sum_congr rfl fun v hv => ?_
    rw [sum_mul]
    exact sum_congr rfl fun z _ => by rw [domain_value,ite_eq_left hv,mul_comm]
  · rintro ⟨v,z⟩ h
    rw [domain_value]
    split
    next hv =>
      rw [outside t e _ z (fun hz => h (mem_image.mpr
        ⟨⟨v,z⟩,mem_sigma.mpr ⟨hv,hz⟩,rfl⟩)),mul_zero]
    · rw [mul_zero]

def start (a b : Vec m) (J : Finset (Fin m)) (x : Vec m) :=
  select univ J (fun i => x i-a i) (fun i => x i-b i)

theorem contribution (e w : ℕ) (a b : Vec (d+d)) (f : Vec (d+d) → ℂ)
    (i : ((Expansion.expand (build ℂ (d+d) n e)).intervals a b).ι) :
    Endpoint.contribution ((Expansion.expand (build ℂ (d+d) n e)).intervals a b) f w i =
      (-1:ℂ)^i.1.card * exactSum (axes (compile n e i.2) e w)
        (indices (compile n e i.2) e (start a b i.1)) (fun p => f p.1) := by
  rw [lattice,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← compile_eq,← mul_assoc]
  rfl
end ECSolve.ShortBox.Window
