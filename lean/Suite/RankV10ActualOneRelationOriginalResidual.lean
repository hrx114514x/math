import Suite.RankV10ActualSingleRelationNegativeLedger
import Suite.RankV10ActualSmallRectangleDescent
import Suite.RankV10FixedBudget
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 1900000

/-- Apply the original fixed-injective Gram residual shift to a real
virtual negative subspace after restriction to the one-relation
hyperplane. It loses only the single relation, not one dimension per
block, and uses the correct old primed projection. -/
theorem actual_one_relation_virtual_negative_space_pays_original_residual
    {A B E E' ι : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [Fintype ι]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (h : A) (hh : Function.Injective (C h))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (I : Finset ι) (e : actualPureOneRelationSpace I→ₗ[ℂ] B) (he : Function.Injective e)
    (Q : (ι→ℂ)→ℝ) (N : Submodule ℂ (ι→ℂ))
    (negative : ∀ x∈N,x≠0→Q x<0)
    (proj : ∀ w : actualPureOneRelationSpace I,
      Q w=‖(gramSpan C U ⊤).orthogonalProjection (C h (e w))‖^2 -
        ‖(Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z}).orthogonalProjection (Cp h (e w))‖^2) :
    Module.finrank ℂ N+surplus C U≤d+1 := by
  classical
  let W := actualPureOneRelationSpace I
  let S := gramSpan C U ⊤
  let Sp := Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z}
  let P := N.comap W.subtype
  let Neg := P.map e
  obtain ⟨shift,hbudget⟩ := projected_negative_index_of_crossgram_at_injective
    C (fun a b => Cp a b) g U Sp h hh d dimE
  have hy : ∀ b : B,
      S.orthogonalProjection (C h (b-(shift b:B)))=S.orthogonalProjection (C h b) ∧
      Sp.orthogonalProjection (Cp h (b-(shift b:B)))=Sp.orthogonalProjection (Cp h b) := by
    intro b
    obtain ⟨hs,hs'⟩ := common_second_kernel_has_zero_old_orthogonal_projections
      C (fun a b => Cp a b) g U h (shift b : B) (shift b).2
    exact ⟨by rw [map_sub,map_sub,hs,sub_zero],
      by rw [map_sub,map_sub,hs',sub_zero]⟩
  have H : Module.finrank ℂ Neg+surplus C U≤d := by
    apply hbudget
    rintro _ ⟨w,hw,rfl⟩ hwne
    have hwn : (w:ι→ℂ)≠0 := fun zero => hwne (by rw [show w=0 from Subtype.ext zero,map_zero])
    have hn := negative w hw hwn
    change ‖S.orthogonalProjection (C h (e w-(shift (e w):B)))‖^2 <
      ‖Sp.orthogonalProjection (Cp h (e w-(shift (e w):B)))‖^2
    rw [(hy (e w)).1,(hy (e w)).2]
    exact sub_neg.mp ((proj w) ▸ hn)
  have hDim := (Submodule.equivMapOfInjective e he P).finrank_eq
  have hLoss := actual_one_relation_negative_subspace_loses_at_most_one_dimension I N
  change Module.finrank ℂ N≤Module.finrank ℂ P+1 at hLoss
  change Module.finrank ℂ P=Module.finrank ℂ Neg at hDim
  omega

 #print axioms actual_one_relation_virtual_negative_space_pays_original_residual
end PPTRank
