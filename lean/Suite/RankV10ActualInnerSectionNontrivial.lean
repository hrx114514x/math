import Suite.RankV10ActualKernelFromWholePacket
namespace PPTRank
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 3900000

/-- A real section of the common-kernel quotient supplies an actual
complement inside the common kernel and hence in the full second space. -/
theorem complement_from_true_inner_section_and_residual
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (T Q Ext : Submodule ℂ B) (c : IsCompl Q Ext)
    (vQ : zeroFiber C U≤Q) (tQ : T≤Q)
    (π : B→ₗ[ℂ] T)
    (rem : ∀ b,b∈Q→b-(π b:B)∈zeroFiber C U)
    (fullIn : ∀ t : T,(∀ u : U,C u t=0)→t=0) :
    T⊔zeroFiber C U=Q ∧ IsCompl T (zeroFiber C U⊔Ext) := by
  have split : T⊔zeroFiber C U=Q := by
    apply le_antisymm (sup_le tQ vQ)
    intro b hb
    exact Submodule.mem_sup.mpr ⟨(π b:B),(π b).property,b-(π b:B),rem b hb,by abel⟩
  have dis : Disjoint T (zeroFiber C U) := by
    apply Submodule.disjoint_def.mpr
    intro b ht hv
    have z := fullIn ⟨b,ht⟩ (fun u=>mem_zeroFiber.mp hv u u.property)
    exact congrArg Subtype.val z
  exact ⟨split,actual_refined_kernel_section_complements_external_and_zero T
    (zeroFiber C U) Q Ext c split dis⟩

/-- Both nontriviality witnesses for the final split follow from actual
old full local support: the inner restriction does not kill its second
space, but does kill a genuine old first direction. -/
theorem genuine_inner_section_both_blocks_nontrivial
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (T Ext : Submodule ℂ B) (c : IsCompl T (zeroFiber C U⊔Ext))
    (s : T→ₗ[ℂ] zeroFiber C U)
    (fullA : ∀ a,(∀ b,C a b=0)→a=0)
    (fullIn : ∀ t : T,(∀ u : U,C u t=0)→t=0)
    (nt : ∃ t : T,t≠0) (k : ∃ u : U,u≠0∧∀ t : T,C u t=0) :
    (∃ (a : A) (t : T),C a ((t:B)-(s t:B))≠0) ∧
      (∃ b : B,b≠0∧b∈zeroFiber C U⊔Ext) := by
  classical
  constructor
  · obtain ⟨t,ht⟩ := nt
    obtain ⟨u,hu⟩ : ∃ u : U,C u t≠0 := by
      by_contra! h
      exact ht (fullIn t h)
    refine ⟨u,t,?_⟩
    rwa [map_sub,mem_zeroFiber.mp (s t).property u u.property,sub_zero]
  · obtain ⟨u,une,uk⟩ := k
    obtain ⟨b,hb⟩ : ∃ b : B,C u b≠0 := by
      by_contra! h
      exact une (Subtype.ext (fullA u h))
    have H : b∈T⊔(zeroFiber C U⊔Ext) :=
      c.sup_eq_top.symm ▸ (Submodule.mem_top : b∈(⊤ : Submodule ℂ B))
    obtain ⟨t,ht,v,hv,rfl⟩ := Submodule.mem_sup.mp H
    refine ⟨v,?_,hv⟩
    intro z
    subst v
    rw [add_zero] at hb
    exact hb (uk ⟨t,ht⟩)

end PPTRank

#print axioms PPTRank.complement_from_true_inner_section_and_residual
#print axioms PPTRank.genuine_inner_section_both_blocks_nontrivial

