import Suite.RankV10ActualLastFiveFullNoMatched
import Suite.RankV10GeneralSegreHopfDescent
import Suite.RankV10NumericalProductFreeFirstSlices
import Suite.RankV10NumericalProductFreeSlices
import Suite.RankV10LiteralFreeNoMatched
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 1500000
/-- At rank n+2, the actual maximal rectangle on an at least five-dimensional
first support cannot be the zero-surplus branch when there are no matched
product rows.  This applies inside a non-extreme product-free core as well. -/
theorem row_exclusion_rank_two_maximal_rectangle_has_surplus_one
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (hA : 5≤Module.finrank ℂ A) (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (firstTwo : ∀ a : A,a≠0→2≤Module.finrank ℂ (LinearMap.range (C a)))
    (secondTwo : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (b₀ : B) (hb : b₀≠0) (U : Submodule ℂ A) (hU : U=LinearMap.ker (C.flip b₀))
    (max : ∀ b : B,b≠0→Module.finrank ℂ (LinearMap.ker (C.flip b))≤Module.finrank ℂ U)
    (noRow : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b)) :
    surplus C U=1 := by
  obtain ⟨H,hH⟩ := Submodule.exists_isCompl U
  have huH := Submodule.finrank_add_eq_of_isCompl hH
  have hr := LinearMap.finrank_range_add_finrank_ker (C.flip b₀)
  rw [←hU] at hr
  have hRank := secondTwo b₀ hb
  have hv : b₀∈zeroFiber C U := by
    apply mem_zeroFiber.mpr
    intro a ha
    have H0 : a∈LinearMap.ker (C.flip b₀) := hU ▸ ha
    exact H0
  have hB0 : 0<Module.finrank ℂ (zeroFiber C U) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨b₀,hv⟩,fun H => hb (congrArg Subtype.val H)⟩
  have hp : 2≤Module.finrank ℂ H := by omega
  have hd := complex_gram_product_free_dimension_bound C H (zeroFiber C U)
    (by omega) hB0 (fun a ha ha0 b hB' hb0 =>
      maximal_fiber_no_product_zero C U H hH.disjoint max ha ha0 hB' hb0)
  have ledger := rectangle_rank_budget g
    (compressed_local_rank_bound_from_crossgram C _ g) U H 2 hE hd
  suffices hz : surplus C U≠0 by omega
  intro hz
  have hdim : Module.finrank ℂ U≤2 := row_exclusion_zero_surplus_old_first_dimension_le_surplus (E':=E') C
    (fun a => Cp a) g fullA fullB U hz noRow 2 hE
  have heU : Module.finrank ℂ U=2 := by omega
  have heA : Module.finrank ℂ A=5 := by omega
  exact actual_last_five_full_zero_surplus_no_matched_false C Cp g fullA fullB heA hE
    (fun b hb => (max b hb).trans (by rw [heU])) firstTwo b₀ hb U hU heU hz noRow

/-- The exact descent needed by the source sharp stopping argument:
a product-free surplus-two core of first dimension at least five
must lose exactly two first directions when descending to surplus one.
Existence and maximality of the selected fiber are proved, not assumed. -/
theorem row_exclusion_rank_two_large_first_has_exact_two_direction_descent
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (hA : 5≤Module.finrank ℂ A) (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (firstTwo : ∀ a : A,a≠0→2≤Module.finrank ℂ (LinearMap.range (C a)))
    (secondTwo : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hB : 0<Module.finrank ℂ B)
    (noRow : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b)) :
    ∃ U : Submodule ℂ A,
      Module.finrank ℂ U+2=Module.finrank ℂ A ∧ surplus C U=1 := by
  have hsub : Module.finrank ℂ (gramSpan C ⊤ ⊤) <
      Module.finrank ℂ A+Module.finrank ℂ B-1 := by
    have hle := Submodule.finrank_le (gramSpan C ⊤ ⊤)
    omega
  have hz := actual_product_zero_of_subcritical_gram_rank C (by omega) hB hsub
  obtain ⟨b₀,U,H,hb,hU,hUH,_,hp,hV,hmax⟩ :=
    choose_maximal_actual_first_zero_fiber C hz secondTwo
  have hSurp := row_exclusion_rank_two_maximal_rectangle_has_surplus_one
    C Cp g fullA fullB hA hE firstTwo secondTwo b₀ hb U hU hmax noRow
  have hr := complex_gram_product_free_dimension_bound C H (zeroFiber C U)
    (by omega) hV (fun a ha ha0 b hB' hb0 =>
      maximal_fiber_no_product_zero C U H hUH.disjoint hmax ha ha0 hB' hb0)
  have ledger := rectangle_rank_budget g (compressed_local_rank_bound_from_crossgram C _ g)
    U H 2 hE hr
  have Hsum := Submodule.finrank_add_eq_of_isCompl hUH
  exact ⟨U,by omega,hSurp⟩

#print axioms row_exclusion_rank_two_large_first_has_exact_two_direction_descent

#print axioms row_exclusion_rank_two_maximal_rectangle_has_surplus_one
/-- Literal core form used by rank-bound Stop(2): first and second
slice rank bounds and exclusion of matched rows follow from the actual
matrix range being product-free, with no inner-core extremality. -/
theorem literal_product_free_surplus_two_large_first_exact_descent
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (hA : 5≤Module.finrank ℂ A)
    (a : Basis I ℂ A) (b : Basis J ℂ B)
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (spanE : Submodule.span ℂ (Set.range (fun p : I×J => C (a p.1) (b p.2)))=⊤)
    (rankX : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ B+2)
    (free : ∀ x : I→ℂ,∀ y : J→ℂ,(fun p : I×J => x p.1*y p.2)≠0 →
      (fun p : I×J => x p.1*y p.2)∉LinearMap.range X.mulVecLin) :
    ∃ U : Submodule ℂ A,Module.finrank ℂ U+2=Module.finrank ℂ A ∧ surplus C U=1 := by
  have hE : Module.finrank ℂ E=Module.finrank ℂ B+2 := by
    have h := matrix_gram_range_finrank_eq_column_span (fun p : I×J => C (a p.1) (b p.2))
    rw [spanE,finrank_top] at h
    rw [←h,←hX]
    exact rankX
  have firstTwo := product_free_range_excludes_nonzero_rank_one_first_slices
    C (fun x y => Cp x y) g a b X hX free fullA
  have secondTwo := product_free_range_excludes_nonzero_rank_one_second_slices
    C (fun x y => Cp x y) g a b X hX free fullB
  have noRow := literal_product_free_gram_forbids_matched_product_rows
    C (fun x y => Cp x y) a b X hX free
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0<Module.finrank ℂ A by omega)
  have hB : 0<Module.finrank ℂ B := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    by_contra! H
    apply hx
    apply fullA
    intro y
    rw [H y,map_zero]
  exact row_exclusion_rank_two_large_first_has_exact_two_direction_descent
    C Cp g fullA fullB hA hE firstTwo secondTwo hB noRow

#print axioms literal_product_free_surplus_two_large_first_exact_descent
end PPTRank
