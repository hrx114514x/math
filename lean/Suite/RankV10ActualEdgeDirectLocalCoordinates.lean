import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1500000

/-- Recognize exact simultaneous direct-sum local coordinates using
actual submodule sums and actual independent dimension budgets. -/
theorem actual_saturated_support_family_has_literal_direct_coordinates
    {A ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (V : ι→Submodule ℂ A)
    (span : (⨆ i,V i)=⊤)
    (dim : (∑ i,Module.finrank ℂ (V i))=Module.finrank ℂ A) :
    ∃ L : (∀ i,V i) ≃ₗ[ℂ] A,
      (∀ x,L x=∑ i,(x i:A)) ∧
      ∀ (i : ι) (x : V i),L (Pi.single i x)=(x:A) := by
  classical
  let F : (∀ i,V i)→ₗ[ℂ] A := ∑ i,(V i).subtype.comp (LinearMap.proj i)
  have eval (x : ∀ i,V i) : F x=∑ i,(x i:A) := by
    simp [F,LinearMap.sum_apply]
  have ext (i : ι) (x : V i) : F (Pi.single i x)=(x:A) := by
    rw [eval,Finset.sum_eq_single i]
    · simp
    · intro j _ hn
      simp [Pi.single_eq_of_ne hn]
    · simp
  have hF : LinearMap.range F=⨆ i,V i := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [eval]
      exact Submodule.sum_mem _ fun i _ => (le_iSup V i) (x i).property
    · apply iSup_le
      intro i x hx
      exact ⟨Pi.single i ⟨x,hx⟩,ext i ⟨x,hx⟩⟩
  have hS : Function.Surjective F := LinearMap.range_eq_top.mp (hF.trans span)
  have dims : Module.finrank ℂ (∀ i,V i)=Module.finrank ℂ A := by
    rw [Module.finrank_pi_fintype,dim]
  let E := LinearEquiv.ofBijective F ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr hS,hS⟩
  exact ⟨E,eval,ext⟩

#print axioms actual_saturated_support_family_has_literal_direct_coordinates
end PPTRank
