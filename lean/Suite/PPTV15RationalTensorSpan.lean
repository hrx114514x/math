import Suite.PPTV15RationalLabelBases
import Suite.PPTV15TensorExpect

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

/-- Fixed complex span of all mixed product words with local
factors taken from given exact subspaces. -/
def productWordSpan (U : R→Submodule ℂ (A→ℂ)) : Submodule ℂ ((R→A)→ℂ) :=
  Submodule.span ℂ {w | ∃ v : R→A→ℂ, (∀ r,v r∈U r) ∧ w=tensorProductVec v}

/-- Products of rational spanning columns suffice for the entire
complex product-word span; no rationality restriction is put on
the vectors whose membership is quantified. -/
theorem rational_productWordSpan (U : R→Submodule ℂ (A→ℂ)) (hU : ∀ r, RationalColumnSpan (U r)) :
    RationalColumnSpan (productWordSpan U) := by
  classical
  choose n E hE using hU
  let C : Matrix (R→A) ((r : R)→Fin (n r)) ℚ := fun x c => ∏ r, E r (x r) (c r)
  obtain ⟨k,D,_,hD⟩ := rational_span_select_basis C
  let col (j : (r : R)→Fin (n r)) (x : R→A) := (C x j:ℂ)
  have hcol (j : (r : R)→Fin (n r)) : col j∈productWordSpan U := by
    apply Submodule.subset_span
    refine ⟨fun r a => (E r a (j r):ℂ),fun r => ?_,?_⟩
    · apply (hE r _).mpr
      refine ⟨Pi.single (j r) 1,?_⟩
      rw [Matrix.mulVec_single_one]
      rfl
    · ext x
      simp [col,C,tensorProductVec]
  have hgen : productWordSpan U≤Submodule.span ℂ (Set.range col) := by
    apply Submodule.span_le.mpr
    rintro w ⟨v,hv,rfl⟩
    choose z hz using fun r => (hE r (v r)).mp (hv r)
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun j => ∏ r,z r (j r),?_⟩
    ext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col,C,Rat.cast_prod,tensorProductVec]
    have ex (r : R) : v r (x r)=∑ j, (E r (x r) j:ℂ)*z r j := by
      rw [← hz r]
      rfl
    simp_rw [ex]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r _
    exact mul_comm _ _
  refine ⟨k,D,fun w => ?_⟩
  rw [← hD w]
  have e (c : ((r : R)→Fin (n r))→ℂ) :
      (∑ j,c j•col j)=cplxRatBasis C*ᵥc := by
    ext x
    simp [Matrix.mulVec,dotProduct,cplxRatBasis,col,mul_comm]
  constructor
  · intro hw
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hgen hw)
    exact ⟨c,(e c).symm.trans hc⟩
  · rintro ⟨c,rfl⟩
    rw [← e]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hcol j))

#print axioms rational_productWordSpan
end
end LeanSuite.PPTSlot
