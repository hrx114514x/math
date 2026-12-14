import Suite.RankV10ActualPrimedProductCoordinates
import Suite.RankV10EqualGramFullIsometry

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 85000

/-- If the real primed rank is at least the length of the exact
product expansion, the conjugated coordinate rows are represented
by a true orthonormal family in the original primed ambient space. -/
theorem primed_product_expansion_has_actual_orthonormal_rows
    {A B E E' K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→B→E) (Cp : A→B→E') (g : CrossGram C Cp)
    (v : OrthonormalBasis K ℂ E) (p : K→A→ₗ[ℂ]ℂ) (q : K→B→ₗ[ℂ]ℂ)
    (factor : ∀ k a b,⟪v k,C a b⟫_ℂ=p k a*q k b)
    (e : I→A) (f : J→B)
    (hRank : Fintype.card K ≤ Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun t : I×J=>Cp (e t.1) (f t.2))))) :
    ∃ w : K→E',Orthonormal ℂ w ∧
      (∀ k,w k∈Submodule.span ℂ (Set.range (fun t : I×J=>Cp (e t.1) (f t.2)))) ∧
      ∀ k i j, ⟪w k,Cp (e i) (f j)⟫_ℂ=(starRingEnd ℂ) (p k (e i))*q k (f j) := by
  classical
  let d (t : I×J) := primedProductCoordinates p q (e t.1) (f t.2)
  let df (t : I×J) := Cp (e t.1) (f t.2)
  have rank : Module.finrank ℂ (EuclideanSpace ℂ K) ≤ Module.finrank ℂ
      (Submodule.span ℂ (Set.range df)) := by simpa only [finrank_euclideanSpace] using hRank
  obtain ⟨T,hT,Tcol⟩ := equal_gram_full_input_has_actual_linear_isometry d df
    (fun i j=>actual_primed_product_coordinates_preserve_gram C Cp g v p q factor
      (e i.1) (e j.1) (f i.2) (f j.2)) rank
  let w (k : K) : E' := T (EuclideanSpace.single k 1)
  have hON : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪T (EuclideanSpace.single i 1),T (EuclideanSpace.single j 1)⟫_ℂ = _
    rw [T.inner_map_map]
    exact orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜:=ℂ)) i j
  refine ⟨w,hON,fun i=>hT _,?_⟩
  intro k i j
  change ⟪T (EuclideanSpace.single k 1),df (i,j)⟫_ℂ=_
  rw [←Tcol (i,j),T.inner_map_map,EuclideanSpace.inner_single_left]
  simp [d,primedProductCoordinates]

end PPTRank

#print axioms PPTRank.primed_product_expansion_has_actual_orthonormal_rows
