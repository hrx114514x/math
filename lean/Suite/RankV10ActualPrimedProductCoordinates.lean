import Suite.RankV10EqualGramIsometricTransport
import Suite.RankV10CodimOneNormalProductExpansion

namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators

noncomputable def primedProductCoordinates
    {A B K : Type*} [Fintype K] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    (p : K→A→ₗ[ℂ]ℂ) (q : K→B→ₗ[ℂ]ℂ) (a : A) (b : B) : EuclideanSpace ℂ K :=
  (WithLp.equiv 2 (K→ℂ)).symm (fun i=> (starRingEnd ℂ) (p i a)*q i b)

/-- Conjugating exactly the first covectors produces the actual
partial-transpose Gram kernel on arbitrary inputs. -/
theorem actual_primed_product_coordinates_preserve_gram
    {A B E E' K : Type*} [Fintype K] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→B→E) (Cp : A→B→E') (g : CrossGram C Cp)
    (v : OrthonormalBasis K ℂ E) (p : K→A→ₗ[ℂ]ℂ) (q : K→B→ₗ[ℂ]ℂ)
    (factor : ∀ k a b,⟪v k,C a b⟫_ℂ=p k a*q k b)
    (a c : A) (b d : B) :
    ⟪primedProductCoordinates p q a b,primedProductCoordinates p q c d⟫_ℂ =
      ⟪Cp a b,Cp c d⟫_ℂ := by
  rw [g, ←v.sum_inner_mul_inner,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← inner_conj_symm (C c b) (v k), factor, factor]
  change (⟪(starRingEnd ℂ) (p k a)*q k b,(starRingEnd ℂ) (p k c)*q k d⟫_ℂ)
    =(starRingEnd ℂ) (p k c*q k b)*(p k a*q k d)
  simp only [RCLike.inner_apply,map_mul,starRingEnd_apply,star_star]
  ring

/-- The new conjugated coordinates map by a genuine linear isometry
into the original primed Gram span, on all actual finite product
basics at once. -/
theorem primed_product_coordinates_have_actual_span_transport
    {A B E E' K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→B→E) (Cp : A→B→E') (g : CrossGram C Cp)
    (v : OrthonormalBasis K ℂ E) (p : K→A→ₗ[ℂ]ℂ) (q : K→B→ₗ[ℂ]ℂ)
    (factor : ∀ k a b,⟪v k,C a b⟫_ℂ=p k a*q k b)
    (e : I→A) (f : J→B) :
    let D := Fintype.linearCombination ℂ
      (fun t : I×J=>primedProductCoordinates p q (e t.1) (f t.2))
    let CpE := Fintype.linearCombination ℂ (fun t : I×J=>Cp (e t.1) (f t.2))
    ∃ φ : LinearMap.range D ≃ₗᵢ[ℂ] LinearMap.range CpE,
      ∀ x : I×J→ℂ, (φ ⟨D x,⟨x,rfl⟩⟩:E')=CpE x :=
  equal_gram_vectors_have_actual_isometric_transport _ _
    (fun i j=>actual_primed_product_coordinates_preserve_gram
      C Cp g v p q factor (e i.1) (e j.1) (f i.2) (f j.2))

end PPTRank

#print axioms PPTRank.primed_product_coordinates_have_actual_span_transport
