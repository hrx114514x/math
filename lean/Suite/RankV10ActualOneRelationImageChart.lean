import Suite.RankV10ActualSingleRelationPivotMixed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The image of a genuinely codimension-one family of second covectors
has a supported single relation; this theorem constructs the relation. -/
theorem actual_one_relation_exists_image_equation
    {B ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup B] [Module ℂ B]
    (f : B→ₗ[ℂ](ι→ℂ))
    (h : Module.finrank ℂ (LinearMap.range f)+1=Fintype.card ι) :
    ∃ r : ι→ℂ, r≠0 ∧
      ∀ x : ι→ℂ, x∈LinearMap.range f ↔ ∑ i,r i*x i=0 := by
  classical
  let S := LinearMap.range f
  have hdim : Module.finrank ℂ ((ι→ℂ)⧸S)=Module.finrank ℂ ℂ := by
    have E := S.finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card] at E
    simp only [Module.finrank_self]
    change Module.finrank ℂ S+1=Fintype.card ι at h
    omega
  let e : ((ι→ℂ)⧸S) ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ hdim
  let L := e.toLinearMap.comp S.mkQ
  let r (i : ι) := L ((Pi.basisFun ℂ ι) i)
  have eval (x : ι→ℂ) : L x=∑ i,r i*x i := by
    have E := (Pi.basisFun ℂ ι).sum_repr x
    have H := congrArg L E
    simpa [r,map_sum,map_smul,mul_comm] using H.symm
  refine ⟨r,?_,?_⟩
  · intro hz
    obtain ⟨x,hx⟩ := S.mkQ_surjective (e.symm (1:ℂ))
    have H : L x=1 := by change e (S.mkQ x)=1; rw [hx,e.apply_symm_apply]
    rw [eval,hz] at H
    simp at H
  · intro x
    rw [← eval]
    change x∈S ↔ e (S.mkQ x)=0
    rw [LinearEquiv.map_eq_zero_iff]
    exact (Submodule.Quotient.mk_eq_zero S).symm

#print axioms actual_one_relation_exists_image_equation
end PPTRank
