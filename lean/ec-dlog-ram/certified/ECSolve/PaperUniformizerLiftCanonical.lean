import ECSolve.PaperQuotientSplitNewton
import ECSolve.PaperUniformizerCoeffTables

namespace ECSolve.ShortBox.Teich
open Primary Polynomial Finset
variable (B : Presentation) (N : ℕ)

theorem compact_congr {f g : ℤ[X]} (h : proj B N f = proj B N g) :
    compact B N f = compact B N g := by
  let q := precision B N
  let _ : NeZero q := ⟨(prec_pos B N).ne'⟩
  rw [proj,RingHom.comp_apply,RingHom.comp_apply,Ideal.Quotient.eq,ideal,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  obtain ⟨v,hv⟩ := h
  have he : AdjoinRoot.mk (modulus B) f - AdjoinRoot.mk (modulus B) g = q • v := by
    simpa [q,precision,nsmul_eq_mul] using hv
  have he' := congrArg (AdjoinRoot.modByMonicHom (monic B)) he
  rw [map_sub,map_nsmul,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk] at he'
  have hh := congrArg (Polynomial.map (Int.castRingHom (ZMod q))) he'
  rw [Polynomial.map_sub,nsmul_eq_mul,Polynomial.map_mul,Polynomial.map_natCast] at hh
  have hz : (q : (ZMod q)[X]) = 0 := by
    rw [← Polynomial.C_eq_natCast,ZMod.natCast_self,map_zero]
  rw [hz,zero_mul,sub_eq_zero] at hh
  exact congrArg integer hh

@[simp] theorem repr_proj (f : ℤ[X]) : reprPoly B N (proj B N f) = compact B N f := by
  unfold reprPoly
  exact compact_congr _ _ (proj_surj B N _).choose_spec

theorem compact_coeff (f : ℤ[X]) (i : ℕ) :
    (compact B N f).coeff i = (f %ₘ modulus B).coeff i % (precision B N:ℤ) := by
  let _ : NeZero (precision B N) := ⟨(prec_pos B N).ne'⟩
  rw [compact,integer_coeff,coeff_map]
  exact ZMod.val_intCast _

theorem low_compact_coeff (f : ℤ[X]) (hf : f.natDegree < B.degree) (i : ℕ) :
    (compact B N f).coeff i = f.coeff i % (precision B N:ℤ) := by
  have hh : f.degree < (modulus B).degree := by
    rw [degree_eq_natDegree (monic B).ne_zero,modulus_degree]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hf)
  rw [compact_coeff,(modByMonic_eq_self_iff (monic B)).mpr hh]

theorem proj_modulus : proj B N (modulus B) = 0 := by
  rw [proj,RingHom.comp_apply,AdjoinRoot.mk_self,map_zero]

end ECSolve.ShortBox.Teich
