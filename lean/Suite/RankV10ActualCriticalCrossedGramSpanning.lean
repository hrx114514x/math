import Suite.RankV10ActualCriticalAffineLeadingCertificates
namespace PPTRank

/-- The actual critical spanning lemma in the manuscript, with no
assumed conservation, primitive certificates, or zero-count theorem. -/
theorem actual_critical_crossed_gram_first_zero_directions_span
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (full : ∀ x,(∀ y,C x y=0)→x=0)
    (max : ∀ y,y≠0→Module.finrank ℂ (LinearMap.ker (C.flip y))≤1)
    (hB : 0<Module.finrank ℂ B)
    (critical : Module.finrank ℂ E+2=Module.finrank ℂ A+Module.finrank ℂ B) :
    Submodule.span ℂ {x : A | ∃ y : B,y≠0 ∧ C x y=0}=⊤ := by
  apply actual_critical_first_zero_directions_span_from_chart_certificates C hB critical
  intro I J K _ _ _ _ _ _ a b e i₀ h
  exact actual_critical_crossed_gram_affine_leading_certificates C Cp g full max critical a b e i₀ h

#print axioms actual_critical_crossed_gram_first_zero_directions_span
end PPTRank
