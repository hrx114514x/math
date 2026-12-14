import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic

namespace PPTRank
set_option maxHeartbeats 1300000

/-- At a saturated (3d+3)-dimensional edge decomposition, a rank-three
inner first support and an at most 3d-dimensional outer first support
are genuinely complementary, and the latter has exact rank 3d. -/
theorem saturated_edge_first_supports_are_complementary
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (U V : Submodule ℂ A) (d : ℕ)
    (ha : Module.finrank ℂ A = 3*(d+1))
    (hU : Module.finrank ℂ U = 3)
    (hV : Module.finrank ℂ V ≤ 3*d)
    (hS : U ⊔ V = ⊤) :
    IsCompl U V ∧ Module.finrank ℂ V = 3*d := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hS,finrank_top,ha,hU] at hdim
  have hI : Module.finrank ℂ (U ⊓ V : Submodule ℂ A) = 0 := by omega
  exact ⟨⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hI),codisjoint_iff.mpr hS⟩,by omega⟩

#print axioms saturated_edge_first_supports_are_complementary
end PPTRank
