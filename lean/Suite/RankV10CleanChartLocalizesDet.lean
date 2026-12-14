import Suite.RankV10CleanChartUnitDetIdeal
import Mathlib.RingTheory.Localization.AtPrime
namespace PPTRank
open scoped Matrix

/-- A polynomial normal matrix with nonzero determinant at the point
gives equality of the literal ideals in the point localization. -/
theorem clean_chart_localization_of_nonvanishing_jacobian
    {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (P : Ideal R) [P.IsPrime] (A : Matrix I I R) (hA : A.det∉P) (x : I→R) :
    (Ideal.span (Set.range (A *ᵥ x))).map (algebraMap R (Localization.AtPrime P)) =
      (Ideal.span (Set.range x)).map (algebraMap R (Localization.AtPrime P)) := by
  let S := Localization.AtPrime P
  let f : R→+*S := algebraMap R S
  have h : IsUnit ((A.map f).det) := by
    change IsUnit (f.mapMatrix A).det
    rw [← f.map_det]
    exact IsLocalization.map_units S (⟨A.det,hA⟩ : P.primeCompl)
  have hL := clean_chart_unit_det_preserves_equations_ideal (A.map f) h (f ∘ x)
  rw [Ideal.map_span,Ideal.map_span]
  have himage (v : I→R) : f '' Set.range v=Set.range (f ∘ v) := by
    ext z
    constructor
    · rintro ⟨w,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨v i,⟨i,rfl⟩,rfl⟩
  rw [himage,himage]
  have hf : f ∘ (A *ᵥ x) = (A.map f) *ᵥ (f ∘ x) := by
    ext i
    exact RingHom.map_mulVec f A x i
  rwa [hf]

#print axioms clean_chart_localization_of_nonvanishing_jacobian
end PPTRank
