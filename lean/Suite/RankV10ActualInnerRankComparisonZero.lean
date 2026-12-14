import Suite.RankV10ActualInnerAdjoinedGram
import Suite.RankV10ActualInnerDifferencePSD

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 2100000

/-- The authentic inner Gram rank comparison forces the literal
projected form to be zero, on every actual vector of the fixed
second coordinate span. The only remaining numerical input is the
upper bound on the actual primed rank after adding the inner row. -/
theorem actual_inner_no_primed_rank_gain_forces_norm_equality
    {I J E E' : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (c : I→J→E) (cp : I→J→E') (d : J→E) (dp : J→E')
    (cross : CrossGram c cp)
    (mixed : ∀ i j k,⟪cp i j,dp k⟫_ℂ=⟪d j,c i k⟫_ℂ)
    (spanOld : Submodule.span ℂ (Set.range fun p : I×J=>cp p.1 p.2)=⊤)
    (pos : (actualGramMatrix d-actualGramMatrix dp).PosSemidef)
    (upper : Module.finrank ℂ (LinearMap.range (partialFirst
       (actualGramMatrix (fun p : Option I×J=>p.1.elim (d p.2) (fun i=>c i p.2)))).mulVecLin) ≤
       Module.finrank ℂ (LinearMap.range (actualGramMatrix (fun p : I×J=>cp p.1 p.2)).mulVecLin)) :
    ∀ x : J→ℂ,‖∑ j,x j•d j‖^2 = ‖∑ j,x j•dp j‖^2 := by
  classical
  obtain ⟨_,_,rank⟩ := actual_projected_inner_extension_PPT_and_increment c cp d dp cross mixed spanOld pos
  let K := actualGramMatrix d-actualGramMatrix dp
  have kdim : Module.finrank ℂ (LinearMap.range K.mulVecLin)=0 := by
    change _ = 0
    rw [rank] at upper
    change Module.finrank ℂ (LinearMap.range K.mulVecLin)=0
    have T : Module.finrank ℂ (LinearMap.range (actualGramMatrix (fun p : I×J=>cp p.1 p.2)).mulVecLin)+
      Module.finrank ℂ (LinearMap.range K.mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range (actualGramMatrix (fun p : I×J=>cp p.1 p.2)).mulVecLin) := upper
    omega
  have Kzero : LinearMap.range K.mulVecLin=⊥ := Submodule.finrank_eq_zero.mp kdim
  intro x
  have hm : K *ᵥ x=0 := by
    have H : K.mulVecLin x ∈ LinearMap.range K.mulVecLin := ⟨x,rfl⟩
    rw [Kzero,Submodule.mem_bot] at H
    exact H
  have diff : star x ⬝ᵥ (K *ᵥ x)=0 := by rw [hm,dotProduct_zero]
  change star x ⬝ᵥ ((actualGramMatrix d-actualGramMatrix dp) *ᵥ x)=0 at diff
  rw [Matrix.sub_mulVec,dotProduct_sub,actual_gram_quadratic_sum,actual_gram_quadratic_sum,
    sub_eq_zero] at diff
  exact_mod_cast diff

end PPTRank

#print axioms PPTRank.actual_inner_no_primed_rank_gain_forces_norm_equality
