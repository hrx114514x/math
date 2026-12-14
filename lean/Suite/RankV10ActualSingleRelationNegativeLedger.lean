import Suite.RankV10ActualSingleRelationPivotMixed
import Mathlib.Tactic.Linarith
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1400000

/-- A genuine negative space in the virtual coordinate space loses at
most one dimension on the actual single-relation hyperplane. -/
theorem actual_one_relation_negative_subspace_loses_at_most_one_dimension
    {ι : Type*} [Fintype ι] (I : Finset ι)
    (N : Submodule ℂ (ι→ℂ)) :
    Module.finrank ℂ N≤Module.finrank ℂ (N.comap (actualPureOneRelationSpace I).subtype)+1 := by
  let W := actualPureOneRelationSpace I
  let f : N→ₗ[ℂ] ℂ := (∑ i∈I,LinearMap.proj i).comp N.subtype
  let P := N.comap W.subtype
  let H : LinearMap.ker f→ₗ[ℂ] P :=
    { toFun := fun x => ⟨⟨(x.1:ι→ℂ),x.2⟩,x.1.2⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hinj : Function.Injective H := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun p : P => ((p:W):ι→ℂ)) h
  have hsur : Function.Surjective H := by
    intro x
    exact ⟨⟨⟨((x:W):ι→ℂ),x.2⟩,(x:W).2⟩,rfl⟩
  have hPQ : Module.finrank ℂ (LinearMap.ker f)=Module.finrank ℂ P :=
    (LinearEquiv.ofBijective H ⟨hinj,hsur⟩).finrank_eq
  have hR := LinearMap.finrank_range_add_finrank_ker f
  have h1 : Module.finrank ℂ (LinearMap.range f)≤1 := by
    simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range f)
  change Module.finrank ℂ N≤Module.finrank ℂ P+1
  omega

/-- The exact one-relation negative-index payment: a negative virtual
space of dimension g corrected on the actual hyperplane by a residual
space of dimension r necessarily obeys g≤r+1. -/
theorem actual_one_relation_negative_space_fits_correcting_residual_plus_one
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (I : Finset ι) (N : Submodule ℂ (ι→ℂ))
    (Q : (ι→ℂ)→ℝ)
    (negative : ∀ x∈N,x≠0→Q x<0)
    (R : actualPureOneRelationSpace I→ₗ[ℂ] E)
    (corrected : ∀ x : actualPureOneRelationSpace I,0≤Q x+‖R x‖^2) :
    Module.finrank ℂ N≤Module.finrank ℂ E+1 := by
  let W := actualPureOneRelationSpace I
  let P := N.comap W.subtype
  let L : P→ₗ[ℂ] E := R.comp P.subtype
  have hL : Function.Injective L := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra H
    let z := x-y
    have hz : L z=0 := by change L (x-y)=0; exact (L.map_sub x y).trans (sub_eq_zero.mpr hxy)
    have hN : (((z:P):W):ι→ℂ)∈N := z.2
    have hne : (((z:P):W):ι→ℂ)≠0 := fun H' => H (Subtype.ext (Subtype.ext H'))
    have hp := corrected (z:W)
    change R (z:W)=0 at hz
    rw [hz,norm_zero,zero_pow (by decide),add_zero] at hp
    exact (not_lt_of_ge hp) (negative _ hN hne)
  have hdim := LinearMap.finrank_le_finrank_of_injective hL
  have hS := actual_one_relation_negative_subspace_loses_at_most_one_dimension I N
  change Module.finrank ℂ N≤Module.finrank ℂ P+1 at hS
  omega

#print axioms actual_one_relation_negative_space_fits_correcting_residual_plus_one
end PPTRank
