import Suite.RankV10FirstSideCorrectionAssembly
namespace PPTRank
open scoped InnerProductSpace Classical
set_option maxHeartbeats 4000000
/-- Pairwise source rigidity corrections can be assembled on one
common complementary first block without assuming that the
pointwise chosen corrections are linear. -/
theorem basis_common_corrections_assemble_both_projected_gram_blocks
    {A B E E' I : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (O H : Submodule ℂ A) (hComp : IsCompl O H) (e : Basis I ℂ H)
    (Q : Submodule ℂ B) (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (hc : ∀ i,∃ a : O,∀ b : Q, S.orthogonalProjection (C ((e i:A)-a) b)=0 ∧
      Sp.orthogonalProjection (Cp ((e i:A)-a) b)=0) :
    ∃ T : Submodule ℂ A, IsCompl O T ∧
      ∀ (h : T) (b : Q), S.orthogonalProjection (C h b)=0 ∧ Sp.orthogonalProjection (Cp h b)=0 := by
  classical
  choose a ha using hc
  let s : H→ₗ[ℂ] O := e.constr ℂ a
  let R : H→ₗ[ℂ] A := H.subtype-O.subtype.comp s
  have hi (i : I) : R (e i)=(e i:A)-a i := by
    change (e i:A)-(s (e i):A)=_
    rw [show s (e i)=a i from e.constr_basis _ _ i]
  let D : Q→H→ₗ[ℂ] S := fun b => S.orthogonalProjection.toLinearMap.comp ((C.flip (b:B)).comp R)
  let Dp : Q→H→ₛₗ[starRingEnd ℂ] Sp := fun b => Sp.orthogonalProjection.toLinearMap.comp ((Cp.flip (b:B)).comp R)
  have hD (b : Q) : D b=0 := e.ext fun i => by
    change S.orthogonalProjection (C (R (e i)) b)=0
    rw [hi]
    exact (ha i b).1
  have hDp (b : Q) : Dp b=0 := e.ext fun i => by
    change Sp.orthogonalProjection (Cp (R (e i)) b)=0
    rw [hi]
    exact (ha i b).2
  refine ⟨LinearMap.range R,corrected_first_side_remains_complement O H hComp s,?_⟩
  rintro ⟨_,y,rfl⟩ b
  exact ⟨DFunLike.congr_fun (hD b) y,DFunLike.congr_fun (hDp b) y⟩
#print axioms basis_common_corrections_assemble_both_projected_gram_blocks
end PPTRank
