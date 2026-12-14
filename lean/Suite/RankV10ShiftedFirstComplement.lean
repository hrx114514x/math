import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic

namespace PPTRank
set_option maxHeartbeats 2200000

/-- Replacing each complementary first input by itself minus a
linear old-input correction preserves a genuine complement.
This is the last subspace step of one-sided rigidity once the
local old-input shifts have been identified. -/
theorem corrected_first_side_remains_complement
    {F : Type*} [AddCommGroup F] [Module ℂ F]
    (A H : Submodule ℂ F) (h : IsCompl A H) (s : H →ₗ[ℂ] A) :
    IsCompl A (LinearMap.range (H.subtype-A.subtype.comp s)) := by
  let W := LinearMap.range (H.subtype-A.subtype.comp s)
  show IsCompl A W
  refine ⟨?_,?_⟩
  · apply Submodule.disjoint_def.mpr
    intro z hz hzW
    obtain ⟨y,hy⟩ := hzW
    change (y:F)-(s y:F)=z at hy
    have hyA : (y:F) ∈ A := by
      have he : (y:F) = z+(s y:F) := (sub_eq_iff_eq_add).mp hy
      rw [he]
      exact A.add_mem hz (s y).2
    have h0 : (y:F)=0 := Submodule.disjoint_def.mp h.disjoint _ hyA y.2
    have hzero : y=0 := Subtype.ext h0
    subst y
    simpa using hy.symm
  · apply codisjoint_iff.mpr
    apply le_antisymm le_top
    intro z _
    obtain ⟨a,b,hz,_⟩ := Submodule.existsUnique_add_of_isCompl h z
    refine Submodule.mem_sup.mpr ⟨(a:F)+(s b:F),A.add_mem a.2 (s b).2,
      (b:F)-(s b:F),⟨b,rfl⟩,?_⟩
    rw [← hz]
    abel

#print axioms corrected_first_side_remains_complement
end PPTRank
