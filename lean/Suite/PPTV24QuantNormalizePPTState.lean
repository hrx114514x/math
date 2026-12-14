import Suite.PPTV24QuantAnchorNormalize
import Suite.PPTV22LinkMarginals
import Suite.GlueV11Actual
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL form marginalL_smul marginalL_psd)
noncomputable section
variable {A B Q : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
local notation "M" => Matrix (A×B) (A×B) ℂ

theorem quantitative_normalize_actual_ppt_state (Z : M) (p : Z.PosSemidef)
    (pt1 : ptLabel Z=Z) (pt2 : ptWord Z=Z) (c : Q→A→ℂ)
    (ε : ℝ) (ep : 0≤ε) (eh : ε≤1/2)
    (h : ∀ q r, |(form (marginalL Z) (c q) (c r)).re-1|≤ε) (q0 : Q) :
    ∃ scale : ℝ, 0<scale ∧ scale≤2 ∧
      let Z' : M := (scale:ℂ)•Z
      Z'.PosSemidef ∧ ptLabel Z'=Z' ∧ ptWord Z'=Z' ∧
      (form (marginalL Z') (c q0) (c q0)).re=1 ∧
      (∀ q, (form (marginalL Z') (c q0-c q) (c q0-c q)).re≤8*ε) ∧
      Z'.trace.re≤2*Z.trace.re ∧ (∀ v, Z'*ᵥv=0↔Z*ᵥv=0) := by
  obtain ⟨s,sp,s2,_,eq,err,tr⟩ := quant_normalize_near_unit_pairs (marginalL Z) (marginalL_psd p) c ε ep eh h q0
  have hm : marginalL ((s:ℂ)•Z)=((s:ℂ)•marginalL Z) := by
    ext i j
    simp only [marginalL,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine ⟨s,sp,s2,LeanSuite.GlueV10.real_smul_psd s sp.le p,?_,?_,?_,?_,?_,?_⟩
  · ext i j
    exact congrFun (congrFun (congrArg (fun X : M => ((s:ℂ)•X : M)) pt1) i) j
  · ext i j
    exact congrFun (congrFun (congrArg (fun X : M => ((s:ℂ)•X : M)) pt2) i) j
  · rwa [hm]
  · intro q
    rw [hm]
    exact err q
  · rw [←link_input_marginal_trace ((s:ℂ)•Z),←link_input_marginal_trace Z,hm]
    exact tr
  · intro v
    rw [Matrix.smul_mulVec_assoc]
    have sn : (s:ℂ)≠0 := by exact_mod_cast sp.ne'
    simp [sp.ne']

#print axioms quantitative_normalize_actual_ppt_state
end
end LeanSuite.PPTSlot
