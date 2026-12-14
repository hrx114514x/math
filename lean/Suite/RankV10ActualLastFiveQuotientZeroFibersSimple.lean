import Suite.RankV10ActualLastFiveQuotientZeroFiberBudget
namespace PPTRank
open scoped InnerProductSpace
/-- In a five-column source core the actual quotient's projective
zero pairs have one-dimensional fibers in both variables. -/
theorem actual_five_column_quotient_product_zero_fibers_simple
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (hA : Module.finrank ℂ A=5) (hB : Module.finrank ℂ B=5)
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (max : ∀ b : B,b≠0 → Module.finrank ℂ (LinearMap.ker (C.flip b))≤2)
    (u : A) (hu : u≠0)
    (W : Submodule ℂ A) (hW : IsCompl (Submodule.span ℂ {u}) W)
    (firstTwo : ∀ a : A,a≠0 → 2≤Module.finrank ℂ (LinearMap.range (C a)))
    (noRow : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (z : W) (y : LinearMap.ker (C u)) (hz : z≠0) (hy : y≠0) (hzy : C z y=0) :
    Module.finrank ℂ (LinearMap.ker ((C.flip (y:B)).comp W.subtype))=1 ∧
    Module.finrank ℂ (LinearMap.ker ((C z).comp (LinearMap.ker (C u)).subtype))=1 := by
  have hSecond := actual_last_five_quotient_zero_fiber_dimension_budget C Cp g fullA fullB hA hE max
    u hu W hW firstTwo noRow z y hz hy hzy
  let L := LinearMap.ker ((C.flip (y:B)).comp W.subtype)
  let K := LinearMap.ker (C.flip (y:B))
  let J : L→ₗ[ℂ] A := W.subtype.comp L.subtype
  have hSub : LinearMap.range J≤K := by
    rintro _ ⟨w,rfl⟩
    exact w.2
  have hNe : LinearMap.range J≠K := by
    intro he
    obtain ⟨w,hw⟩ : u∈LinearMap.range J := he ▸ (show u∈K from y.2)
    have hm : u∈W := hw ▸ (w.1:W).2
    exact hu ((Submodule.disjoint_def.mp hW.disjoint) _
      (Submodule.subset_span (show u∈({u}:Set A) from rfl)) hm)
  have hLT := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hSub hNe)
  have hJ : Function.Injective J := fun a b h => Subtype.ext (Subtype.ext h)
  rw [LinearMap.finrank_range_of_inj hJ] at hLT
  have hK := max y (fun e => hy (Subtype.ext e))
  change Module.finrank ℂ K≤2 at hK
  change Module.finrank ℂ L=1 ∧ _
  have hPosL : 0<Module.finrank ℂ L := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨z,hzy⟩,fun e => hz (congrArg Subtype.val e)⟩
  have hPosR : 0<Module.finrank ℂ (LinearMap.ker ((C z).comp (LinearMap.ker (C u)).subtype)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨y,hzy⟩,fun e => hy (congrArg Subtype.val e)⟩
  exact ⟨by omega,by omega⟩
#print axioms actual_five_column_quotient_product_zero_fibers_simple
end PPTRank
