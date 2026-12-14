import Suite.FKSSamplingBoundedIntegerKernel

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

private def directionEval (v : E → ℚ) : (E → ℚ) →ₗ[ℚ] ℚ :=
  ∑ e, v e • LinearMap.proj e

private theorem directionEval_apply (v w : E → ℚ) :
    directionEval v w = ∑ e, w e * v e := by
  simp [directionEval,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Redundant active rows do not affect the small integral null witness:
restrict to an independent family of the actual rows, then extend its
annihilation to all active rows by linearity. -/
theorem sampling_actual_bounded_integer_kernel (A : I → E → ℤ)
    (hA : ∀ i e, |A i e| ≤ 1) (v : E → ℚ) (hv : v ≠ 0)
    (hK : ∀ i, ∑ e, (A i e : ℚ) * v e = 0) :
    ∃ d : E → ℤ, d ≠ 0 ∧ (∀ i, ∑ e, A i e*d e = 0) ∧
      ∀ e, |d e| ≤ (((2*Fintype.card E+1)^Fintype.card E : ℕ) : ℤ) := by
  classical
  let a (i : I) (e : E) := (A i e : ℚ)
  obtain ⟨s,hs,hsmax⟩ := exists_maximal_linearIndepOn ℚ a
  letI : Fintype s := Fintype.ofFinite s
  let W := Submodule.span ℚ (Set.range (fun i : s => a i.val))
  have hFull (i : I) : a i ∈ W := by
    by_cases h : i ∈ s
    · exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
    · obtain ⟨c,hc,hMem⟩ := hsmax i h
      have H : c • a i ∈ W := by
        apply (Submodule.span_mono ?_) hMem
        rintro _ ⟨j,hj,rfl⟩
        exact ⟨⟨j,hj⟩,rfl⟩
      have HH := W.smul_mem c⁻¹ H
      rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at HH
  have hW : W ≤ LinearMap.ker (directionEval v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr ((directionEval_apply v (a i)).trans (hK i))
  obtain ⟨p,hp⟩ : ∃ p,v p ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hnot : W ≠ ⊤ := by
    intro h
    have HH : Pi.single p (1:ℚ) ∈ W := h.symm ▸ Submodule.mem_top
    have H := LinearMap.mem_ker.mp (hW HH)
    rw [directionEval_apply] at H
    apply hp
    simpa [Pi.single_apply,ite_mul] using H
  have hsCard : Fintype.card s < Fintype.card E := by
    have HF := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnot)
    have hh : Module.finrank ℚ W = Fintype.card s := finrank_span_eq_card hs
    simpa only [hh,finrank_top,Module.finrank_fintype_fun_eq_card] using HF
  obtain ⟨d,hd,hAn,hBd⟩ := sampling_bounded_integer_kernel (fun i : s => A i.val)
    (fun i => hA i.val) hsCard
  let u (e : E) := (d e : ℚ)
  have hU : W ≤ LinearMap.ker (directionEval u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [directionEval_apply]
    show (∑ e,(A i.val e:ℚ)*(d e:ℚ))=0
    exact_mod_cast hAn i
  refine ⟨d,hd,?_,hBd⟩
  intro i
  have H := LinearMap.mem_ker.mp (hU (hFull i))
  rw [directionEval_apply] at H
  change (∑ e,(A i e:ℚ)*(d e:ℚ))=0 at H
  exact_mod_cast H

#print axioms sampling_actual_bounded_integer_kernel
end
end FKS
