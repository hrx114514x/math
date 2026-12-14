import Suite.RankV10ActualOneRelationGramCoefficientIdentity
import Suite.RankV10ActualOneRelationChartRightInverse
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1600000

noncomputable def actualOneRelationUnprimedRows
    {A B E ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (I : Finset ι) (C : A→ₗ[ℂ] B→ₗ[ℂ] E)
    (v : ι→E) (e : actualPureOneRelationSpace I→ₗ[ℂ] B) :
    A→ₗ[ℂ] actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ) where
  toFun a := LinearMap.pi (fun i=>((innerSL ℂ (v i)).toLinearMap.comp (C a)).comp e)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    funext i
    change ⟪v i,C (a+b) (e x)⟫_ℂ=⟪v i,C a (e x)⟫_ℂ+⟪v i,C b (e x)⟫_ℂ
    rw [map_add,LinearMap.add_apply,inner_add_right]
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    funext i
    change ⟪v i,C (c•a) (e x)⟫_ℂ=c*⟪v i,C a (e x)⟫_ℂ
    rw [map_smul,LinearMap.smul_apply,inner_smul_right]

noncomputable def actualOneRelationPrimedRows
    {A B E ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (I : Finset ι) (Cp : A→B→ₗ[ℂ] E)
    (v : ι→E) (e : actualPureOneRelationSpace I→ₗ[ℂ] B)
    (a : A) : actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ) :=
  LinearMap.pi (fun i=>((innerSL ℂ (v i)).toLinearMap.comp (Cp a)).comp e)

theorem actual_one_relation_orthonormal_basis_rows_supply_mixed_identity
    {A B E E' ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U : Submodule ℂ A) (I : Finset ι)
    (P : B→ₗ[ℂ]actualPureOneRelationSpace I) (e : actualPureOneRelationSpace I→ₗ[ℂ] B)
    (he : ∀ w,P (e w)=w)
    (l : ι→U→ₗ[ℂ] ℂ)
    (v : OrthonormalBasis ι ℂ (gramSpan C U ⊤))
    (vp : OrthonormalBasis ι ℂ (Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z}))
    (old : ∀ i (u : U) b,⟪(v i:E),C u b⟫_ℂ=l i u*(P b:ι→ℂ) i)
    (oldp : ∀ i (u : U) b,⟪(vp i:E'),Cp u b⟫_ℂ=star (l i u)*(P b:ι→ℂ) i)
    (h : A) :
    let D := actualOneRelationUnprimedRows I C (fun i=>(v i:E)) e h
    let Dp := actualOneRelationPrimedRows I Cp (fun i=>(vp i:E')) e h
    ∀ x y : actualPureOneRelationSpace I,
      (∑ i,(star ((x:ι→ℂ) i)*Dp y i) • l i)=
      ∑ i,(star (D x i)*(y:ι→ℂ) i) • l i := by
  change ∀ x y : actualPureOneRelationSpace I, _
  apply actual_one_relation_coefficient_identity_from_crossed_gram C Cp g U I e l
    (fun i=>(v i:E)) (fun i=>(vp i:E')) ?_ ?_ h
  · intro u w
    let z : gramSpan C U ⊤ :=
      ⟨C u (e w),Submodule.subset_span ⟨u,u.property,e w,Submodule.mem_top,rfl⟩⟩
    have H := congrArg Subtype.val (v.sum_repr' z)
    simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_inner,z,old,he] using H.symm
  · intro u w
    let z : Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z} :=
      ⟨Cp u (e w),Submodule.subset_span ⟨u,u.property,e w,rfl⟩⟩
    have H := congrArg Subtype.val (vp.sum_repr' z)
    simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_inner,z,oldp,he] using H.symm

#print axioms actual_one_relation_orthonormal_basis_rows_supply_mixed_identity
end PPTRank
