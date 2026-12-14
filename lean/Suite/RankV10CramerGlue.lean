import Suite.RankV10CramerCancel

namespace PPTRank
set_option maxHeartbeats 1800000

/-- Compatible raw Cramer fractions with no common irreducible minor
factor really admit a single global numerator without any denominator.
No user-supplied reduced representation is needed. The geometry that
supplies no common irreducible factor is a separate premise. -/
theorem compatible_cramer_cross_products_have_global_coordinate
    {R I : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (minor num : I → R) (j₀ : I) (hne : minor j₀ ≠ 0)
    (cross : ∀ j, minor j₀ * num j = num j₀ * minor j)
    (nodiv : ∀ p, Irreducible p → ∃ j, ¬p ∣ minor j) :
    ∃ value : R, ∀ j, num j = minor j * value := by
  obtain ⟨d,p,g,hred,hd,hp⟩ := UniqueFactorizationMonoid.exists_reduced_factors (minor j₀) hne (num j₀)
  have hg : g ≠ 0 := by intro hz; apply hne; simpa [hz] using hd.symm
  have hd₀ : d ≠ 0 := by intro hz; apply hne; simpa [hz] using hd.symm
  have hcross (j : I) : d * num j = p * minor j := by
    apply mul_left_cancel₀ hg
    calc
      g * (d * num j) = minor j₀ * num j := by rw [← mul_assoc, hd]
      _ = num j₀ * minor j := cross j
      _ = g * (p * minor j) := by rw [← mul_assoc, hp]
  obtain ⟨u,hu⟩ := reduced_denominator_unit_of_minor_cross_products p d minor num hd₀ hred hcross nodiv
  refine ⟨(↑u⁻¹ : R) * p, fun j => ?_⟩
  have hu' := congrArg (fun r : R => (↑u⁻¹ : R) * r) (hcross j)
  dsimp only at hu'
  rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at hu'
  calc
    num j = ↑u⁻¹ * (p * minor j) := hu'
    _ = minor j * (↑u⁻¹ * p) := by ring

#print axioms compatible_cramer_cross_products_have_global_coordinate
end PPTRank
