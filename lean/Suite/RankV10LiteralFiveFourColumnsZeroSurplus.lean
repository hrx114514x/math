import Suite.RankV10TwoGroupsFourColumnsSelectedK
import Suite.RankV10LiteralLastFiveSelectedSecondFiberTwo
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical ComplexOrder
set_option maxHeartbeats 5000000
/-- Source last-five zero-surplus branch at actual second dimension
four, with no supplied selected direction or selected fiber size. -/
theorem literal_last_five_four_columns_zero_surplus_extreme_false
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (hA : Module.finrank ℂ A=5) (hB : Module.finrank ℂ B=4)
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (max : ∀ b : B,b≠0 → Module.finrank ℂ (LinearMap.ker (C.flip b))≤2)
    (firstTwo : ∀ a : A,a≠0 → 2≤Module.finrank ℂ (LinearMap.range (C a)))
    (v : B) (hv : v≠0) (U : Submodule ℂ A) (hU : U=LinearMap.ker (C.flip v))
    (dim : Module.finrank ℂ U=2) (hS : surplus C U=0)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ) • X)
    (hRank : 2≤Module.finrank ℂ (LinearMap.range X.mulVecLin)) :
    False := by
  classical
  have hV : 0<Module.finrank ℂ (zeroFiber C U) := by
    have H : v∈zeroFiber C U := mem_zeroFiber.mpr fun a ha =>
      (show a∈LinearMap.ker (C.flip v) from hU ▸ ha)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,H⟩,fun H => hv (congrArg Subtype.val H)⟩
  obtain ⟨l₁,l₂,T₁,T₂,fac,ort,both,_⟩ := literal_extreme_two_dimensional_zero_surplus_actual_two_classes
    C (fun a => Cp a) g fullA fullB U hS a b X hX extreme hRank dim hE
  obtain ⟨u,hu,hk,w,z,hz⟩ := two_actual_groups_find_selected_fiber_dimension_two_in_four_columns
    C U dim hB (zeroFiber C U) hV rfl hS
    (compressed_local_rank_bound_from_crossgram C (fun a b => Cp a b) g)
    firstTwo l₁ l₂ T₁ T₂ fac ort both
  exact literal_last_five_actual_selected_second_fiber_dimension_two_false C Cp g fullA fullB hA hE max
    v U hU dim u (fun H => hu (Subtype.ext H)) u.2 hk w ⟨z,hz⟩ a b X hX extreme hRank
#print axioms literal_last_five_four_columns_zero_surplus_extreme_false
end PPTRank

