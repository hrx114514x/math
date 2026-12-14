import Suite.RankV10ActualCoreExternalLedger
import Suite.RankV10ActualPurePacketInnerSecondShape
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2200000

/-- The actual external proportional classes saturate the genuine
residual budget at the only two-first tight surplus-one branch. -/
theorem actual_tight_two_core_external_geometry_saturates
    {A B E E' T Γ : Type} [Fintype Γ]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b=>C a b) (fun a b=>Cp a b))
    (U : Submodule ℂ A) (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (l : Γ→U→ₗ[ℂ] ℂ)
    (ext : ∀ i,l i∉(LinearMap.ker f).dualAnnihilator)
    (distinct : ∀ i j,i≠j→¬∃ c:ℂ,l i=c • l j)
    (n : Γ→Type) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)] [∀ i,Nonempty (n i)]
    (emb : ∀ i,EuclideanSpace ℂ (n i)→ₗ[ℂ] B)
    (P : ∀ i,B→ₗ[ℂ] EuclideanSpace ℂ (n i))
    (hp : ∀ i x,P i (emb i x)=x)
    (crossP : ∀ i j,i≠j→∀ x,P i (emb j x)=0)
    (J : ∀ i,EuclideanSpace ℂ (n i)→ₗᵢ[ℂ] E)
    (old : ∀ (u : U) i x,C u (emb i x)=l i u • J i x)
    (rem : B→ₗ[ℂ] B) (split : ∀ y,y=rem y+∑ i,emb i (P i y))
    (inner : ∀ u : U,f u=0→∀ y,C u (rem y)=0)
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (tight : Module.finrank ℂ U=d+1) (s : surplus C U=1) (t : Module.finrank ℂ T=2) :
    Fintype.card Γ+surplus C U=d := by
  obtain ⟨hT,hAnn⟩ := actual_core_dual_annihilator_readout f hf
  obtain ⟨hU,hExt⟩ := row_exclusion_external_count_of_core_span C Cp g fullA fullB noRows
    U (LinearMap.ker f).dualAnnihilator l ext distinct n emb P hp crossP J old rem split
    (fun u hu=>inner u ((hAnn u).mp hu)) d dimE
  rw [tight,hT,t] at hU
  omega

theorem actual_two_core_tight_old_first_has_nonzero_killed_direction
    {U T : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (d : ℕ) (hd : 2≤d)
    (hu : Module.finrank ℂ U=d+1) (ht : Module.finrank ℂ T=2) :
    ∃ u : U,u≠0 ∧ f u=0 := by
  have H := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,ht,hu] at H
  have pos : 0<Module.finrank ℂ (LinearMap.ker f) := by omega
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  exact ⟨u,fun h=>hu (Subtype.ext h),u.property⟩

theorem actual_two_core_tight_has_nonzero_old_input_killing_whole_inner
    {A B E T : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (P : ActualPureSecondPeeling (C.comp U.subtype))
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (core : ∀ u : U,f u=0→∀ b : P.retained,C u b=0)
    (d : ℕ) (hd : 2≤d) (tight : Module.finrank ℂ U=d+1) (t : Module.finrank ℂ T=2) :
    let Q := LinearMap.range (actualPureInnerSecondEmbedding C U P f)
    ∃ u : U,u≠0∧∀ q : Q,C u q=0 := by
  intro Q
  obtain ⟨u,hn,hf0⟩ := actual_two_core_tight_old_first_has_nonzero_killed_direction f hf d hd tight t
  refine ⟨u,hn,?_⟩
  intro q
  obtain ⟨z,hz⟩ := q.property
  change C u (q:B)=0
  rw [←hz]
  exact actual_pure_inner_second_core_factor_on_kernel C U P f core u hf0 z

#print axioms actual_two_core_tight_has_nonzero_old_input_killing_whole_inner
#print axioms actual_two_core_tight_old_first_has_nonzero_killed_direction
#print axioms actual_tight_two_core_external_geometry_saturates
end PPTRank
