import Suite.RankV10ActualInnerSectionComplement
namespace PPTRank
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 3900000

/-- The old null second fiber has zero projection in each actual
external group. This is forced by the old row identity and not a
separately assumed splitting relation. -/
theorem actual_old_zero_fiber_le_normalized_common_kernel
    {A B E E' ι : Type} [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U : Submodule ℂ A) (l : ι→U→ₗ[ℂ] ℂ)
    (n K : ι→Type) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    (emb : ∀ i,EuclideanSpace ℂ (n i)→ₗ[ℂ] B)
    (P : ∀ i,B→ₗ[ℂ] EuclideanSpace ℂ (n i))
    (hP : ∀ i x,P i (emb i x)=x)
    (J : ∀ i,EuclideanSpace ℂ (n i)→ₗᵢ[ℂ] E)
    (Jp : ∀ i,EuclideanSpace ℂ (n i)→ₗᵢ[ℂ] E')
    (old : ∀ (u : U) i x,C u (emb i x)=l i u • J i x)
    (oldp : ∀ (u : U) i x,Cp u (emb i x)=star (l i u) • Jp i x)
    (u₀ : ι→U) (hu₀ : ∀ i,l i (u₀ i)=1)
    (gen : ∀ i,K i→B)
    (cover : ∀ i b,b-emb i (P i b)∈Submodule.span ℂ (Set.range (gen i)))
    (sep : ∀ i k,∃ u : U,l i u=1∧C u (gen i k)=0) :
    zeroFiber C U≤⨅ i, LinearMap.ker (P i) := by
  intro b hb
  rw [Submodule.mem_iInf]
  intro i
  obtain ⟨M,_,row,_,_,_⟩ := normalized_group_whole_old_projections C Cp g U
    (l i) (emb i) (P i) (hP i) (J i) (Jp i) (fun u=>old u i) (fun u=>oldp u i)
    (u₀ i) (hu₀ i) (gen i) (cover i) (sep i)
  have left := row (u₀ i) b (P i b)
  have right := row (u₀ i) (emb i (P i b)) (P i b)
  rw [hP] at right
  have e := left.trans right.symm
  rw [mem_zeroFiber.mp hb (u₀ i) (u₀ i).property,inner_zero_right,
      old,hu₀,one_smul,LinearIsometry.inner_map_map] at e
  exact LinearMap.mem_ker.mpr (inner_self_eq_zero.mp e.symm)

/-- If the actual old packet splits off the complete old null fiber,
the original common kernel is exactly retained section plus null
fiber, without assuming an additional rank or dimension identity. -/
theorem actual_common_kernel_from_whole_packet_complement
    {B : Type*} [AddCommGroup B] [Module ℂ B]
    (T V Q X : Submodule ℂ B) (c : IsCompl Q X)
    (old : IsCompl (T⊔X) V) (tQ : T≤Q) (vQ : V≤Q) :
    T⊔V=Q ∧ IsCompl T (V⊔X) := by
  have h : T⊔V=Q := by
    apply le_antisymm (sup_le tQ vQ)
    intro b hb
    have bC : b∈(T⊔X)⊔V := old.sup_eq_top.symm ▸ (Submodule.mem_top : b∈(⊤ : Submodule ℂ B))
    obtain ⟨y,hy,v,hv,eq⟩ := Submodule.mem_sup.mp bC
    obtain ⟨t,ht,x,hx,rfl⟩ := Submodule.mem_sup.mp hy
    have ex : x=b-(t+v) := by rw [←eq]; abel
    have hq : x∈Q := ex.symm ▸ Q.sub_mem hb (Q.add_mem (tQ ht) (vQ hv))
    have hz : x=0 := Submodule.disjoint_def.mp c.disjoint x hq hx
    rw [hz,add_zero] at eq
    exact Submodule.mem_sup.mpr ⟨t,ht,v,hv,eq⟩
  exact ⟨h,actual_refined_kernel_section_complements_external_and_zero T V Q X c h
    ((Submodule.disjoint_def.mpr fun t ht hv=>
      Submodule.disjoint_def.mp old.disjoint t ((show T≤T⊔X from le_sup_left) ht) hv))⟩

end PPTRank

#print axioms PPTRank.actual_old_zero_fiber_le_normalized_common_kernel
#print axioms PPTRank.actual_common_kernel_from_whole_packet_complement

