import Suite.RankV10SourceLastFiveNoMatchedArbitraryCriticalFiber
import Suite.RankV10EdgeFiveActualLocalScalar
import Suite.RankV10TwoActualGroupsCommonFiberBudget
import Suite.RankV10FiveFullFirstSupport
namespace PPTRank
open scoped InnerProductSpace Classical

/-- The original last five-row, zero-surplus obstruction, for an
arbitrary second dimension and without assuming extremality of the
inner core. All local quotient hypotheses are derived. -/
theorem actual_last_five_full_zero_surplus_no_matched_false
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (hA : Module.finrank ℂ A=5) (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (max : ∀ b : B,b≠0→Module.finrank ℂ (LinearMap.ker (C.flip b))≤2)
    (firstTwo : ∀ a : A,a≠0→2≤Module.finrank ℂ (LinearMap.range (C a)))
    (v : B) (hv : v≠0) (U : Submodule ℂ A) (hU : U=LinearMap.ker (C.flip v))
    (dim : Module.finrank ℂ U=2) (surp : surplus C U=0)
    (noRow : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b)) : False := by
  have hV : 0<Module.finrank ℂ (zeroFiber C U) := by
    have H : v∈zeroFiber C U := mem_zeroFiber.mpr fun a ha =>
      (show a∈LinearMap.ker (C.flip v) from hU ▸ ha)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,H⟩,fun H => hv (congrArg Subtype.val H)⟩
  obtain ⟨l₁,l₂,T₁,T₂,fac,ort,both,_⟩ := row_exclusion_two_dimensional_zero_surplus_actual_two_classes
    C (fun a => Cp a) g fullA fullB U surp noRow dim hE
  obtain ⟨_,u,hu,hk,_,w,z,hz⟩ := two_actual_old_groups_force_five_columns_and_three_selected_kernel
    C U dim (zeroFiber C U) hV rfl surp
    (compressed_local_rank_bound_from_crossgram C (fun a b => Cp a b) g) firstTwo l₁ l₂ T₁ T₂ fac ort both
  have huA : (u:A)≠0 := fun H => hu (Subtype.ext H)
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl (Submodule.span ℂ {(u:A)})
  have hFull := source_first_zero_plane_quotient_has_full_first_support C u huA v U hU dim u.2 W hW w ⟨z,hz⟩
  have hScalar := row_exclusion_last_five_maximal_zero_plane_scalar_projection C (fun a => Cp a) g fullA fullB
    hA hE max u huA W hW hFull noRow
  exact source_last_five_arbitrary_selected_critical_fiber_excludes_no_matched_product
    C Cp g fullA hA hE u huA (by omega) max W hW hFull hScalar noRow

#print axioms actual_last_five_full_zero_surplus_no_matched_false
end PPTRank
