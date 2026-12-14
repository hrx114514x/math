import Suite.RankV10ActualNormalDirectionsAffineParameters
import Suite.RankV10ThreeByNZeroComponentDimension
namespace PPTRank
open scoped InnerProductSpace Classical
set_option maxHeartbeats 3400000
/-- In the rank-n+1 three-row system the component span is the entire
orthogonal complement of its actual fixed-first slice. -/
theorem actual_three_by_n_old_fiber_eq_normal
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E') (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A=3) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B,b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : A) (hx : x≠0) (hK : LinearMap.ker (C x)≠⊥) :
    gramSpan C ⊤ (LinearMap.ker (C x))=(LinearMap.range (C x))ᗮ := by
  obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA x hx
  have h := three_by_n_zero_component_image_dimension C Cp g e hE htwo (by rw [he]; exact hK)
  rw [he] at h
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,_,b,hb,rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    exact (orthog_of_product_zero g (show C x b=0 from hb) a v).1
  · rw [h]
    have R := Submodule.finrank_add_finrank_orthogonal (LinearMap.range (C x))
    have K := LinearMap.finrank_range_add_finrank_ker (C x)
    omega
#print axioms actual_three_by_n_old_fiber_eq_normal
end PPTRank
