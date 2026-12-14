import Suite.PPTV22NuclearNorm
import Suite.PPTV15FormBound
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
open LeanSuite.GlueV10 (form)
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "C" => Matrix D D ℂ

theorem probe_complex_cs (u v : D→ℂ) :
    ‖star u ⬝ᵥ v‖≤quadRoot u*quadRoot v := by
  calc
    _ ≤ ∑ i, ‖u i‖*‖v i‖ := by
      unfold dotProduct
      simpa only [Pi.star_apply,norm_mul,norm_star] using
        (norm_sum_le Finset.univ fun i => star (u i)*v i)
    _ ≤ _ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
      simp only [Complex.sq_norm] at h
      change (∑ i, ‖u i‖*‖v i‖)^2≤quadSize u*quadSize v at h
      have r : (quadRoot u*quadRoot v)^2=quadSize u*quadSize v := by
        rw [mul_pow]; simp [quadRoot,Real.sq_sqrt (quadSize_nonneg _)]
      exact le_of_sq_le_sq (by rwa [r]) (mul_nonneg (quadRoot_nonneg _) (quadRoot_nonneg _))

theorem probe_form_sqrt (X : C) (hx : X.PosSemidef) (u v : D→ℂ) :
    form X u v=star (hx.sqrt*ᵥu) ⬝ᵥ (hx.sqrt*ᵥv) := by
  have h : hx.sqrtᴴ*hx.sqrt=X := by rw [hx.posSemidef_sqrt.isHermitian.eq]; simpa [pow_two] using hx.sq_sqrt
  conv_lhs => rw [← h]
  simp only [form,Matrix.mulVec_mulVec,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

theorem probe_form_sub_contract (Q R : C) (q : Q.PosSemidef) (r : R.PosSemidef)
    (tot : Q+R=1) (u v : D→ℂ) :
    ‖form (Q-R) u v‖≤quadRoot u*quadRoot v := by
  let U : D⊕D→ℂ := Sum.elim (q.sqrt*ᵥu) (r.sqrt*ᵥu)
  let V : D⊕D→ℂ := Sum.elim (q.sqrt*ᵥv) (-(r.sqrt*ᵥv))
  have h (w : D→ℂ) :
      quadSize (q.sqrt*ᵥw)+quadSize (r.sqrt*ᵥw)=quadSize w := by
    have j (X : C) (p : X.PosSemidef) :
        form X w w=((quadSize (p.sqrt*ᵥw):ℝ):ℂ) := by
      rw [probe_form_sqrt X p,←form_one_real]
      simp [form]
    have a : form (Q+R) w w=form Q w w+form R w w := by simp [form,Matrix.add_mulVec,dotProduct_add]
    rw [tot,j Q q,j R r,form_one_real] at a
    exact_mod_cast a.symm
  have hu : quadRoot U=quadRoot u := by
    unfold quadRoot
    congr 1
    simpa [U,quadSize,Fintype.sum_sum_type] using h u
  have hv : quadRoot V=quadRoot v := by
    unfold quadRoot
    congr 1
    simpa [V,quadSize,Fintype.sum_sum_type,Complex.normSq_neg] using h v
  have f : form (Q-R) u v=star U ⬝ᵥ V := by
    have fe : form (Q-R) u v=form Q u v-form R u v := by simp [form,Matrix.sub_mulVec,dotProduct_sub]
    rw [fe,probe_form_sqrt Q q,probe_form_sqrt R r]
    simp [U,V,dotProduct,Fintype.sum_sum_type,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [f,←hu,←hv]
  exact probe_complex_cs _ _

theorem probe_trace_outer (X : C) (u v : D→ℂ) :
    (X*pairOuter u v).trace=form X v u := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,pairOuter,form,dotProduct,Matrix.mulVec,Pi.star_apply]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem probe_binary_trace_duality (Q R X : C) (q : Q.PosSemidef) (r : R.PosSemidef) (tot : Q+R=1) :
    (((Q-R)*X).trace).re≤nuclearSize X := by
  apply le_nuclearSize
  intro D
  conv_lhs => rw [←D.eq,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [probe_trace_outer,mul_comm (quadRoot (D.u i))]
  exact (Complex.re_le_norm _).trans (probe_form_sub_contract Q R q r tot _ _)

#print axioms probe_binary_trace_duality
end
end LeanSuite.PPTSlot
