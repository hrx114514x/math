import Suite.RankV10ActualVirtualGroupsParseval
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace
set_option maxHeartbeats 1700000

theorem actual_virtual_group_count_on_reindexed_one_relation
    {A B E E' ι σ : Type*} [Fintype ι] [Fintype σ]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (fullB : ∀ y,(∀ a,C a y=0)→y=0)
    (U : Submodule ℂ A) (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (n : ι→Type*) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    (j : (Σ i,n i) ≃ σ) (I : Finset σ)
    (e : actualPureOneRelationSpace I→ₗ[ℂ] B) (he : Function.Injective e)
    (M : ∀ i,A→ₗ[ℂ] Matrix (n i) (n i) ℂ)
    (hit : ∀ i,∃ h,(M i h)ᴴ*M i h≠M i h*(M i h)ᴴ)
    (proj : ∀ h (w : actualPureOneRelationSpace I),
      actualVirtualGroupsSignedNorm (fun i=>M i h) (fun q=>(w:σ→ℂ) (j q))=
      ‖(gramSpan C U ⊤).orthogonalProjection (C h (e w))‖^2 -
        ‖(Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z}).orthogonalProjection (Cp h (e w))‖^2) :
    Fintype.card ι+surplus C U≤d+1 := by
  classical
  obtain ⟨h,hh,hn⟩ := exists_simultaneously_nonnormal_injective C n M
    (exists_injective_ppt_slice C (fun a b=>Cp a b) g fullB) hit
  obtain ⟨N,hN,hneg⟩ := actual_virtual_groups_have_full_negative_space (fun i=>M i h) hn
  let F : ((Σ i,n i)→ℂ) ≃ₗ[ℂ](σ→ℂ) := LinearEquiv.funCongrLeft ℂ ℂ j.symm
  let Ns := N.map F.toLinearMap
  let Q (x : σ→ℂ) := actualVirtualGroupsSignedNorm (fun i=>M i h) (fun q=>x (j q))
  have Hneg : ∀ x∈Ns,x≠0→Q x<0 := by
    rintro _ ⟨x,hx,rfl⟩ hne
    have H : x≠0 := fun z => hne (by rw [z,map_zero])
    have rep : (fun q=>F x (j q))=x := by
      funext q
      change x (j.symm (j q))=x q
      rw [j.symm_apply_apply]
    change actualVirtualGroupsSignedNorm (fun i=>M i h) (fun q=>F x (j q)) <0
    rw [rep]
    exact hneg x hx H
  have H := actual_one_relation_virtual_negative_space_pays_original_residual
    C Cp g U h hh d dimE I e he Q Ns Hneg (proj h)
  have hd := (Submodule.equivMapOfInjective F.toLinearMap F.injective N).finrank_eq
  change Module.finrank ℂ N=Module.finrank ℂ Ns at hd
  rwa [←hd,hN] at H

#print axioms actual_virtual_group_count_on_reindexed_one_relation
end PPTRank
