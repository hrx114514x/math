import Mathlib.RingTheory.LocalProperties.Submodule
namespace PPTRank

/-- Exact affine local-to-global for a particular Koszul boundary.  A
primitive in every maximal localization produces an ordinary affine
primitive in the original finite free chain modules. -/
theorem affine_koszul_boundary_if_maximal_local_primitives
    {R Y Z : Type*} [CommRing R] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]
    (D : Y→ₗ[R] Z) (z : Z)
    (hLocal : ∀ (P : Ideal R) [P.IsMaximal],
      ∃ y : LocalizedModule P.primeCompl Y,
        IsLocalizedModule.map P.primeCompl
          (LocalizedModule.mkLinearMap P.primeCompl Y)
          (LocalizedModule.mkLinearMap P.primeCompl Z) D y=
        LocalizedModule.mkLinearMap P.primeCompl Z z) :
    ∃ y : Y,D y=z := by
  have hz : z∈LinearMap.range D := by
    apply Submodule.mem_of_localization_maximal
      (fun P _ => LocalizedModule P.primeCompl Z)
      (fun P _ => LocalizedModule.mkLinearMap P.primeCompl Z) z (LinearMap.range D)
    intro P hP
    rw [← LinearMap.range_localizedMap_eq_localized₀_range
      P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl Y)
      (LocalizedModule.mkLinearMap P.primeCompl Z) D]
    exact hLocal P
  exact hz

#print axioms affine_koszul_boundary_if_maximal_local_primitives
end PPTRank
