import Suite.RankV10SourceLastFiveSecondFiberTwo
import Suite.RankV10FiveActualLocalScalar
import Suite.RankV10FiveFullFirstSupport
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical ComplexOrder
set_option maxHeartbeats 4800000
/-- Literal rank n+2 obstruction in the source's last-five branch,
when the selected killed slice's second zero fiber has dimension 2.
All local scalar, quotient and spanning conditions are derived. -/
theorem literal_last_five_actual_selected_second_fiber_dimension_two_false
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b,C a b=0) → a=0) (fullB : ∀ b, (∀ a,C a b=0) → b=0)
    (hA : Module.finrank ℂ A=5) (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (max : ∀ b : B,b≠0 → Module.finrank ℂ (LinearMap.ker (C.flip b))≤2)
    (v : B) (U : Submodule ℂ A) (hU : U=LinearMap.ker (C.flip v))
    (dim : Module.finrank ℂ U=2) (u : A) (hu : u≠0) (huU : u∈U)
    (hB : Module.finrank ℂ (LinearMap.ker (C u))=2)
    (w : LinearMap.ker (C u)) (hit : ∃ z : U,C z w≠0)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0≤r ∧ Y=(r:ℂ) • X)
    (hRank : 2≤Module.finrank ℂ (LinearMap.range X.mulVecLin)) :
    False := by
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl (Submodule.span ℂ {u})
  have hFull := source_first_zero_plane_quotient_has_full_first_support C u hu v U hU dim huU W hW w hit
  have hScalar := literal_last_five_maximal_zero_plane_scalar_projection C (fun a => Cp a) g fullA fullB
    hA hE max u hu W hW hFull a b X hX extreme hRank
  exact source_last_five_rows_second_fiber_two_excludes_extreme C Cp g fullA hA hE u hu hB W hW hFull hScalar a b X hX extreme
#print axioms literal_last_five_actual_selected_second_fiber_dimension_two_false
end PPTRank
