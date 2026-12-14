import Suite.PPTProductZerosAppendixCRTLift
import Suite.PPTProductZerosAppendixMinpolyResidueConjugate

open scoped NumberField
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 700000

/-- One multiplicative generator determines a field automorphism. -/
theorem appendix_field_equiv_eq_on_units_generator
    {k : Type} [Field k] (u : kˣ) (hu : ∀ x : kˣ, x ∈ Subgroup.zpowers u)
    (φ ψ : k ≃+* k) (h : φ (u:k) = ψ (u:k)) : φ = ψ := by
  ext z
  by_cases hz : z = 0
  · simp [hz]
  · obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hu (Units.mk0 z hz))
    have e : (u:k)^n = z :=
      (Units.val_zpow_eq_zpow_val u n).symm.trans (congrArg Units.val hn)
    calc
      φ z = φ ((u:k)^n) := congrArg φ e.symm
      _ = ψ ((u:k)^n) := by simp only [map_zpow₀,h]
      _ = ψ z := congrArg ψ e

/-- Actual decomposition-group residue restriction surjectivity in a normal
number field, proved by finite CRT and conjugate minimal-polynomial roots. -/
theorem appendix_residue_restriction_is_surjective
    {K : Type} [Field K] [NumberField K] [Normal ℚ K] {q : ℕ} [Fact q.Prime]
    (a : AppendixArithmeticPlace K q) : AppendixResidueRestrictionSurjective a := by
  classical
  intro τ
  let k := AppendixResidueField a
  letI : Fintype k := Fintype.ofFinite k
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α:=kˣ)
  obtain ⟨x,hx,zeros⟩ := appendix_residue_lift_zero_on_other_conjugate_primes a (u:k)
  obtain ⟨σ,hσ⟩ := appendix_residue_automorphism_value_is_conjugate a x τ
  rw [hx] at hσ
  have stabilizes : appendixDecompositionPreserves a σ := by
    by_contra hh
    rw [zeros σ hh] at hσ
    exact Units.ne_zero u (τ.injective (hσ.symm.trans (map_zero τ).symm))
  refine ⟨σ,stabilizes,appendix_field_equiv_eq_on_units_generator u hu _ _ ?_⟩
  rw [← hx,appendix_actual_residue_restriction_reduce,hx]
  exact hσ

#print axioms appendix_field_equiv_eq_on_units_generator
#print axioms appendix_residue_restriction_is_surjective
end
end LeanSuite.PPTSlot
