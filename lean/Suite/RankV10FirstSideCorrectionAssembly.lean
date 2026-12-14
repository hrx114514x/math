import Suite.RankV10ShiftedFirstComplement
import Suite.RankGram
import Mathlib.Analysis.InnerProductSpace.Projection

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2400000

/-- If each new first basis direction agrees with one old-direction
correction after projection, the corrections assemble into a single
linear complementary block. This step itself never assumes the
correction assignment is linear. -/
theorem basis_old_corrections_assemble_complement
    {F B E I : Type*}
    [AddCommGroup F] [Module ℂ F] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (A H : Submodule ℂ F) (h : IsCompl A H) (e : Basis I ℂ H)
    (C : F →ₗ[ℂ] B →ₗ[ℂ] E)
    (hc : ∀ i, ∃ a : A, C (e i : F) = C a) :
    ∃ U : Submodule ℂ F, IsCompl A U ∧ ∀ x ∈ U, C x = 0 := by
  classical
  choose a ha using hc
  let s : H →ₗ[ℂ] A := e.constr ℂ a
  let P : H →ₗ[ℂ] F := H.subtype-A.subtype.comp s
  have hP : C.comp P = 0 := by
    apply e.ext
    intro i
    change C ((e i : F)-(s (e i) : F)) = 0
    rw [map_sub,show s (e i) = a i from e.constr_basis _ _ i,ha,sub_self]
  refine ⟨LinearMap.range P,corrected_first_side_remains_complement A H h s,?_⟩
  rintro x ⟨y,rfl⟩
  exact DFunLike.congr_fun hP y

/-- Actual old/new Gram orthogonality after the assembled projected
corrections. The Gram target subspace is the one containing all old
columns, so this states literal cross-block vanishing in the original
ambient inner product. -/
theorem basis_old_corrections_give_actual_orthogonal_first_blocks
    {F B E I : Type*}
    [AddCommGroup F] [Module ℂ F] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A H : Submodule ℂ F) (h : IsCompl A H) (e : Basis I ℂ H)
    (C : F →ₗ[ℂ] B →ₗ[ℂ] E) (W : Submodule ℂ E)
    (hW : ∀ a ∈ A, ∀ b, C a b ∈ W)
    (hc : ∀ i, ∃ a : A, ∀ b, W.orthogonalProjection (C (e i : F) b) = W.orthogonalProjection (C a b)) :
    ∃ U : Submodule ℂ F, IsCompl A U ∧
      ∀ a ∈ A, ∀ d ∈ U, ∀ b c, inner (𝕜 := ℂ) (C a b) (C d c) = 0 := by
  let D : F →ₗ[ℂ] B →ₗ[ℂ] W := W.orthogonalProjection.toLinearMap.compRight.comp C
  have hD (i : I) : ∃ a : A, D (e i : F) = D a := by
    obtain ⟨a,ha⟩ := hc i
    exact ⟨a,LinearMap.ext ha⟩
  obtain ⟨U,hU,hDU⟩ := basis_old_corrections_assemble_complement A H h e D hD
  refine ⟨U,hU,?_⟩
  intro a ha d hd b c
  have hz : W.orthogonalProjection (C d c) = 0 := by
    change D d c = 0
    rw [hDU d hd,LinearMap.zero_apply]
  have H := (Submodule.orthogonalProjection_eq_zero_iff.mp hz)
  exact (Submodule.mem_orthogonal W _).mp H (C a b) (hW a ha b)

#print axioms basis_old_corrections_assemble_complement
#print axioms basis_old_corrections_give_actual_orthogonal_first_blocks
end PPTRank
