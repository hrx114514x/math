import Suite.RankV10TwoActualGroupsCommonFiberBudget
import Suite.RankV10EdgeZeroSurplusTwoClasses
import Suite.RankV10LiteralFreeNoMatched
import Suite.RankV10NumericalProductFreeFirstSlices
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical ComplexOrder
set_option maxHeartbeats 5000000
/-- The original zero-surplus old plane cannot occur on four columns
of the literal product-free PPT core, independently of extremality. -/
theorem literal_old_zero_surplus_two_plane_product_free_common_fiber_budget
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (v : B) (hv : v≠0) (U : Submodule ℂ A) (hU : U=LinearMap.ker (C.flip v))
    (dim : Module.finrank ℂ U=2) (hS : surplus C U=0)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (free : ∀ l : I→ℂ,∀ r : J→ℂ,
      (fun p : I×J => l p.1*r p.2)≠0 → (fun p : I×J => l p.1*r p.2)∉LinearMap.range X.mulVecLin) :
    Module.finrank ℂ (zeroFiber C U)+4≤Module.finrank ℂ B := by
  classical
  have hV : 0<Module.finrank ℂ (zeroFiber C U) := by
    have H : v∈zeroFiber C U := mem_zeroFiber.mpr fun a ha =>
      (show a∈LinearMap.ker (C.flip v) from hU ▸ ha)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,H⟩,fun H => hv (congrArg Subtype.val H)⟩
  have firstTwo := product_free_range_excludes_nonzero_rank_one_first_slices C (fun a => Cp a) g a b X hX free fullA
  have noRow := literal_product_free_gram_forbids_matched_product_rows C (fun a => Cp a) a b X hX free
  obtain ⟨l₁,l₂,T₁,T₂,fac,ort,both,_⟩ := row_exclusion_two_dimensional_zero_surplus_actual_two_classes
    C (fun a => Cp a) g fullA fullB U hS noRow dim hE
  exact (two_actual_old_groups_force_five_columns_and_three_selected_kernel
    C U dim (zeroFiber C U) hV rfl hS
    (compressed_local_rank_bound_from_crossgram C (fun a b => Cp a b) g)
    firstTwo l₁ l₂ T₁ T₂ fac ort both).1
#print axioms literal_old_zero_surplus_two_plane_product_free_common_fiber_budget
end PPTRank

