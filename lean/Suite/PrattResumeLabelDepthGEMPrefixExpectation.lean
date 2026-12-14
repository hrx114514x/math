import Suite.PrattResumeLabelDepthStickMassLaw

namespace Pratt
open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators Classical
noncomputable section

/-- The actual first n GEM weights have sum of squared weights of
expectation at most one half, uniformly over the prefix length. -/
theorem pratt_GEM_finite_expected_square_le_half (n : ℕ) :
    (∫ U, (∑ i∈Finset.range n,prattLabelStickWeight U i^2) ∂prattWalkUniformProduct)≤1/2 := by
  rw [integral_finset_sum _ (fun i _=>pratt_label_stick_weight_power_integrable i 2)]
  have EI (i : ℕ) : (∫ U,prattLabelStickWeight U i^2 ∂prattWalkUniformProduct)=(1/3:ℝ)^(i+1) := by
    have H := (pratt_label_stick_moments i 2).2
    norm_num at H ⊢
    exact H
  simp_rw [EI]
  have hs : HasSum (fun i : ℕ=>(1/3:ℝ)^(i+1)) (1/2) := by
    have H := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/3:ℝ)) (by norm_num : (1/3:ℝ)<1)).mul_right (1/3:ℝ)
    simpa only [←pow_succ,show (1-(1/3:ℝ))⁻¹*(1/3)=1/2 by norm_num] using H
  exact (hs.summable.sum_le_tsum _ (fun i _=>by positivity)).trans_eq hs.tsum_eq

/-- True GEM infinite telescope for the smooth-test comparison.
A and B are the conditional expectation functions given the stick
lengths before integrating them out. The finite conditional comparison
is kept explicit, while the limiting coefficient 1/2 is derived here. -/
theorem pratt_GEM_prefix_comparison_at_limit
    (A B : ℕ→(ℕ→ℝ)→ℝ) (a b D : ℝ) (hD : 0≤D)
    (iA : ∀ n,Integrable (A n) prattWalkUniformProduct)
    (iB : ∀ n,Integrable (B n) prattWalkUniformProduct)
    (H : ∀ n,∀ᵐ U ∂prattWalkUniformProduct,
      |A n U-B n U|≤D*(∑ j∈Finset.range n,prattLabelStickWeight U j^2))
    (LA : Tendsto (fun n=>∫ U,A n U ∂prattWalkUniformProduct) atTop (𝓝 a))
    (LB : Tendsto (fun n=>∫ U,B n U ∂prattWalkUniformProduct) atTop (𝓝 b)) :
    |a-b|≤D/2 := by
  have each (n : ℕ) :
      |(∫ U,A n U ∂prattWalkUniformProduct)-(∫ U,B n U ∂prattWalkUniformProduct)|≤D/2 := by
    rw [←integral_sub (iA n) (iB n),←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have H1 : Integrable
        (fun U=>D*(∑ j∈Finset.range n,prattLabelStickWeight U j^2)) prattWalkUniformProduct :=
      (integrable_finset_sum _ (fun j _=>pratt_label_stick_weight_power_integrable j 2)).const_mul D
    calc
      _ ≤ _ := integral_mono_ae ((iA n).sub (iB n)).norm H1 (by
        filter_upwards [H n] with U hU
        simpa only [Real.norm_eq_abs] using hU)
      _ = D*(∫ U, (∑ j∈Finset.range n,prattLabelStickWeight U j^2) ∂prattWalkUniformProduct) :=
        integral_const_mul _ _
      _ ≤ D/2 := (mul_le_mul_of_nonneg_left (pratt_GEM_finite_expected_square_le_half n) hD).trans_eq
        (by ring)
  exact le_of_tendsto ((LA.sub LB).abs) (Eventually.of_forall each)

end
end Pratt

#print axioms Pratt.pratt_GEM_finite_expected_square_le_half
#print axioms Pratt.pratt_GEM_prefix_comparison_at_limit
