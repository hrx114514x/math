import Suite.RankV10ActualSingleRelationMixedCoefficients
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace PPTRank
set_option maxHeartbeats 750000

/-- Actual first core rank at least three gives the needed core pivot
outside every pair's plane, including pairs involving appended rows. -/
theorem actual_one_relation_third_covector_exists
    {ι V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (I : Finset ι) (cov : ι→V)
    (h : 3≤Module.finrank ℂ (Submodule.span ℂ (cov '' (I:Set ι)))) :
    ∀ i j,∃ k∈I,cov k∉Submodule.span ℂ ({cov i,cov j}:Set V) := by
  classical
  intro i j
  by_contra! H
  have hsub : Submodule.span ℂ (cov '' (I:Set ι))≤Submodule.span ℂ ({cov i,cov j}:Set V) :=
    Submodule.span_le.mpr (by rintro _ ⟨k,hk,rfl⟩; exact H k hk)
  have hUpper := Submodule.finrank_mono hsub
  let s : Finset V := {cov i,cov j}
  have hs : (s:Set V)={cov i,cov j} := by ext z; simp [s]
  have hc : s.card≤2 := by
    by_cases H : cov i=cov j <;> simp [s,H]
  have hFin := finrank_span_finset_le_card (R:=ℂ) s
  change Module.finrank ℂ (Submodule.span ℂ (s:Set V))≤s.card at hFin
  rw [hs] at hFin
  omega

#print axioms actual_one_relation_third_covector_exists
end PPTRank
