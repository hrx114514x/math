import Suite.RankV10ActualPurePacketCoreUnprimedRows
import Suite.RankV10ActualSingleRelationPivotMixed
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2000000

/-- A genuine old peel packet attaches all ordinary coordinates freely
to the actual retained core chart. Its one relation stays on core
labels, with no ordinary coefficient in that relation. -/
theorem actual_pure_packet_adds_free_coordinates_to_core_hyperplane
    {A B E ι : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (P : ActualPureSecondPeeling (C.comp U.subtype))
    (I : Finset ι) (R : P.retained→ₗ[ℂ](ι→ℂ))
    (rr : LinearMap.range R=actualPureOneRelationSpace I) :
    ∃ F : B→ₗ[ℂ]((ι⊕P.index)→ℂ),
      (∀ b i,F b (Sum.inl i)=R (P.project b) i) ∧
      (∀ b i,F b (Sum.inr i)=P.coord i b) ∧
      LinearMap.range F=actualPureOneRelationSpace (I.map Function.Embedding.inl) := by
  classical
  let F : B→ₗ[ℂ]((ι⊕P.index)→ℂ) :=
    LinearMap.pi (Sum.elim (fun i=>(LinearMap.proj i).comp (R.comp P.project)) P.coord)
  have inl (b : B) (i : ι) : F b (Sum.inl i)=R (P.project b) i := rfl
  have inr (b : B) (i : P.index) : F b (Sum.inr i)=P.coord i b := rfl
  have mem (x : (ι⊕P.index)→ℂ) :
      x∈actualPureOneRelationSpace (I.map Function.Embedding.inl) ↔
      (fun i=>x (Sum.inl i))∈actualPureOneRelationSpace I := by
    change (∑ i∈I.map Function.Embedding.inl,LinearMap.proj i) x=0 ↔
      (∑ i∈I,LinearMap.proj i) (fun i=>x (Sum.inl i))=0
    simp [LinearMap.sum_apply,Finset.sum_map]
  refine ⟨F,inl,inr,?_⟩
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    apply (mem _).mpr
    have H := LinearMap.mem_range_self R (P.project b)
    rwa [rr] at H
  · intro x hx
    have H := (mem x).mp hx
    rw [←rr] at H
    obtain ⟨y,hy⟩ := H
    let b : B := (y:B)+∑ i,x (Sum.inr i) • P.column i
    refine ⟨b,?_⟩
    have pr : P.project b=y := by
      simp [b,P.project_id,P.project_column]
    funext j
    cases j with
    | inl i => rw [inl,pr,hy]
    | inr j =>
      rw [inr]
      simp [b,P.coord_retained,P.coord_column,eq_comm]

#print axioms actual_pure_packet_adds_free_coordinates_to_core_hyperplane
end PPTRank
