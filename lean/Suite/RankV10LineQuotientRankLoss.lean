import Suite.RankV10QuotientRegularExtraZero

namespace PPTRank

/-- The literal quotient by a nonzero line loses at most one rank of
a derivative or any other linear map. -/
theorem line_quotient_loses_at_most_one_rank
    {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (D : V →ₗ[ℂ] E) (z : E) (hz : z ≠ 0) :
    Module.finrank ℂ (LinearMap.range D) ≤
      Module.finrank ℂ (LinearMap.range ((Submodule.span ℂ {z}).mkQ.comp D)) + 1 := by
  let L := Submodule.span ℂ {z}
  let R := LinearMap.range D
  let T := L.mkQ.comp D
  let S := L.mkQ.comp R.subtype
  let K := LinearMap.ker S
  let KtoL : K →ₗ[ℂ] L :=
    (R.subtype.comp K.subtype).codRestrict L (fun k =>
      (Submodule.Quotient.mk_eq_zero L).mp (LinearMap.mem_ker.mp k.2))
  have hi : Function.Injective KtoL := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : L => (w:E)) h
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have hLine : Module.finrank ℂ L = 1 := finrank_span_singleton hz
  have hRange : LinearMap.range S = LinearMap.range T := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨v,hv⟩ := b.2
      exact ⟨v,congrArg L.mkQ hv⟩
    · rintro ⟨v,rfl⟩
      exact ⟨⟨D v,⟨v,rfl⟩⟩,rfl⟩
  have hRank := S.finrank_range_add_finrank_ker
  rw [hRange] at hRank
  change Module.finrank ℂ (LinearMap.range T) + Module.finrank ℂ K = Module.finrank ℂ R at hRank
  change Module.finrank ℂ R ≤ Module.finrank ℂ (LinearMap.range T) + 1
  omega

#print axioms line_quotient_loses_at_most_one_rank
end PPTRank
