import Suite.RankV10ActualOneRelationOrthogonalGroupEmbedding
import Suite.RankV10ActualSingleRelationOldSpaceBlock
import Suite.RankV10ActualOneRelationGroupPivotNormalization
import Suite.RankV10ActualOneRelationProjectedFamilies
import Suite.RankV10ActualOneRelationGroupedReindex
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace
set_option maxHeartbeats 3500000

/-- A genuine full pure-row expansion on one relation, with proportional
classes normalized in the actual old basis, gives the sharp original
surplus-one bound. The family, adjoints, all nonnormal witnesses and
negative space are constructed from the crossed Gram and no-row
obstruction, not assumed. -/
theorem actual_one_relation_normalized_proportional_groups_bound
    {A B E E' ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (cross : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (noRows : NoMatchedProductRow (fun a b=>C a b) (fun a b=>Cp a b))
    (fullB : ∀ y,(∀ a,C a y=0)→y=0)
    (U : Submodule ℂ A) (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (I : Finset ι)
    (P : B→ₗ[ℂ] actualPureOneRelationSpace I) (e : actualPureOneRelationSpace I→ₗ[ℂ] B)
    (he : ∀ w,P (e w)=w) (hzero : LinearMap.ker P≤zeroFiber C U)
    (l : ι→U→ₗ[ℂ] ℂ) (hnz : ∀ i,l i≠0)
    (v : OrthonormalBasis ι ℂ (gramSpan C U ⊤))
    (vp : OrthonormalBasis ι ℂ (Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z}))
    (old : ∀ i (u : U) b,⟪(v i:E),C u b⟫_ℂ=l i u*(P b:ι→ℂ) i)
    (oldp : ∀ i (u : U) b,⟪(vp i:E'),Cp u b⟫_ℂ=star (l i u)*(P b:ι→ℂ) i)
    (third : ∀ i j,∃ k∈I,l k∉Submodule.span ℂ ({l i,l j}:Set (U→ₗ[ℂ]ℂ)))
    (G : Γ→Finset ι) (rep : Γ→ι) (repG : ∀ g,rep g∈G g)
    (group : ∀ g i, i∈G g→∀ j,j∈G g↔∃ c:ℂ,l i=c • l j)
    (normalize : ∀ g i,i∈G g→l i=l (rep g))
    (J : (Σ g,{i // i∈G g}) ≃ ι) (Jval : ∀ q,J q=q.2.1) :
    Fintype.card Γ+surplus C U≤d+1 := by
  classical
  let S := gramSpan C U ⊤
  let Sp := Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z}
  let D := actualOneRelationUnprimedRows I C (fun i=>(v i:E)) e
  let Dp := actualOneRelationPrimedRows I Cp (fun i=>(vp i:E')) e
  have mix (a : A) := actual_one_relation_orthonormal_basis_rows_supply_mixed_identity
    C Cp cross U I P e he l v vp old oldp a
  choose k hk hkG u hu huk using (fun g=>actual_one_relation_group_has_old_normalizing_direction
    I (G g) l (rep g) (repG g) (hnz (rep g)) (normalize g) third)
  let n (g : Γ) := {i // i∈G g}
  let M (g : Γ) : A→ₗ[ℂ] Matrix (n g) (n g) ℂ :=
    actualOneRelationVirtualGroupFamily I (G g) (k g) (hk g) D
  have rows (g : Γ) (a : A) (w : actualPureOneRelationSpace I) (j : n g) :=
    actual_one_relation_group_family_represents_old_coordinates_at_old_space I (G g)
      (k g) (hk g) (hkG g) l hnz third (group g) D Dp mix (u g) (hu g) (huk g) a w j
  have hit (g : Γ) : ∃ a,(M g a)ᴴ*M g a≠M g a*(M g a)ᴴ := by
    letI : Nonempty (n g) := ⟨⟨rep g,repG g⟩⟩
    let Pu := (actualOneRelationGroupRestriction I (G g)).comp P
    have surjP : Function.Surjective P := fun w=>⟨e w,he w⟩
    have hp : Function.Surjective Pu :=
      (actual_one_relation_group_restriction_surjective I (G g) (k g) (hk g) (hkG g)).comp surjP
    have vv : Orthonormal ℂ (fun j : n g=>(v j:E)) :=
      (v.orthonormal.comp_linearIsometry S.subtypeₗᵢ).comp Subtype.val Subtype.val_injective
    have vvp : Orthonormal ℂ (fun j : n g=>(vp j:E')) :=
      (vp.orthonormal.comp_linearIsometry Sp.subtypeₗᵢ).comp Subtype.val Subtype.val_injective
    have idM : M g (u g)=1 := by
      apply actual_one_relation_virtual_matrix_at_identity_direction I (G g) (k g) (hk g) (hkG g)
      intro w j hj
      change ⟪(v j:E),C (u g) (e w)⟫_ℂ=_
      rw [old,he,hu g j hj,one_mul]
    apply actual_old_orthonormal_matrix_group_is_nonnormal_somewhere C Cp cross noRows
      _ _ vv vvp Pu hp (M g) (u g) idM
    · intro a b j
      have H := (rows g a (P b) j).1
      change _ = ⟪(v j:E),C a (e (P b))⟫_ℂ at H
      change _ = (M g a *ᵥ (fun p : n g=>(P b:ι→ℂ) p)) j
      rw [H]
      have hp := (actual_old_projections_agree_on_same_second_chart_fiber C Cp cross U P e he hzero a b).1
      rw [← S.inner_orthogonalProjection_eq_of_mem_left (v j),hp,S.inner_orthogonalProjection_eq_of_mem_left]
    · intro a b j
      have H := (rows g a (P b) j).2
      change _ = ⟪(vp j:E'),Cp a (e (P b))⟫_ℂ at H
      change _ = ((M g a)ᴴ *ᵥ (fun p : n g=>(P b:ι→ℂ) p)) j
      rw [H]
      have hp := (actual_old_projections_agree_on_same_second_chart_fiber C Cp cross U P e he hzero a b).2
      rw [← Sp.inner_orthogonalProjection_eq_of_mem_left (vp j),hp,Sp.inner_orthogonalProjection_eq_of_mem_left]
  apply actual_virtual_group_count_on_reindexed_one_relation C Cp cross fullB U d dimE
    n J I e (Function.LeftInverse.injective he) M hit
  intro a w
  apply actual_virtual_groups_parseval (v.reindex J.symm) (vp.reindex J.symm)
  · intro g j
    have H := (rows g a w j).1.symm
    change ⟪(v j:E),C a (e w)⟫_ℂ=(M g a *ᵥ (fun p : n g=>(w:ι→ℂ) p.1)) j at H
    simp only [OrthonormalBasis.reindex_apply,Equiv.symm_symm,Jval,
      Submodule.inner_orthogonalProjection_eq_of_mem_left]
    rw [show (fun p : n g => (w:ι→ℂ) (J ⟨g,p⟩))=(fun p : n g=>(w:ι→ℂ) p.1) from
      funext (fun p => congrArg (fun i=>(w:ι→ℂ) i) (Jval ⟨g,p⟩))]
    exact H
  · intro g j
    have H := (rows g a w j).2.symm
    change ⟪(vp j:E'),Cp a (e w)⟫_ℂ=((M g a)ᴴ *ᵥ (fun p : n g=>(w:ι→ℂ) p.1)) j at H
    simp only [OrthonormalBasis.reindex_apply,Equiv.symm_symm,Jval,
      Submodule.inner_orthogonalProjection_eq_of_mem_left]
    rw [show (fun p : n g => (w:ι→ℂ) (J ⟨g,p⟩))=(fun p : n g=>(w:ι→ℂ) p.1) from
      funext (fun p => congrArg (fun i=>(w:ι→ℂ) i) (Jval ⟨g,p⟩))]
    exact H

#print axioms actual_one_relation_normalized_proportional_groups_bound
end PPTRank
