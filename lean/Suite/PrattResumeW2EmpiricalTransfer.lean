import Suite.PrattResumeW2Glue
import Suite.PrattResumeLabelDepthWeightedEmpirical
import Suite.PrattResumeLabelDepthScalarTransfer

namespace Pratt
open MeasureTheory Set Filter
open scoped Topology BigOperators Classical
noncomputable section

private theorem uniform_weight_cap {I : Type*} (P : Finset I) (h : 0<P.card) :
    (0:ℝ) < ∑ i∈P, (1:ℝ) := by
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h

def prattUniformFiniteMark {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Finset I) (h : 0<P.card) (f : I→X) : ProbabilityMeasure X :=
  prattLabelFiniteAtomicProbability P (fun _=>1) f (fun _ _=>zero_le_one) (uniform_weight_cap P h)

private theorem uniform_finite_mark_apply {I X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Finset I) (h : 0<P.card) (f : I→X) (S : Set X) :
    (prattUniformFiniteMark P h f : Measure X) S=
      ENNReal.ofReal ((P.filter (fun i=>f i∈S)).card/(P.card:ℝ)) := by
  classical
  unfold prattUniformFiniteMark
  rw [pratt_label_finite_atomic_probability_apply]
  simp

theorem pratt_uniform_same_samples_cost_mem {I : Type*}
    (P : Finset I) (h : 0<P.card) (a b : I→ℝ) :
    (∑ i∈P,(a i-b i)^2)/(P.card:ℝ) ∈
      prattQuadraticCouplingCosts (prattUniformFiniteMark P h a : Measure ℝ)
        (prattUniformFiniteMark P h b : Measure ℝ) := by
  classical
  let J := prattUniformFiniteMark P h (fun i=>(a i,b i))
  have HA : (J : Measure (ℝ×ℝ)).map Prod.fst=prattUniformFiniteMark P h a := by
    ext S hS
    rw [Measure.map_apply measurable_fst hS]
    simp only [J,uniform_finite_mark_apply] <;> rfl
  have HB : (J : Measure (ℝ×ℝ)).map Prod.snd=prattUniformFiniteMark P h b := by
    ext S hS
    rw [Measure.map_apply measurable_snd hS]
    simp only [J,uniform_finite_mark_apply] <;> rfl
  refine ⟨J,inferInstance,HA,HB,?_,?_⟩
  · change Integrable (fun p : ℝ×ℝ=>(p.1-p.2)^2)
      (prattLabelFiniteAtomicMeasure P (fun _=>1/(∑ i∈P,(1:ℝ))) (fun i=>(a i,b i)))
    rw [prattLabelFiniteAtomicMeasure,integrable_finset_sum_measure]
    intro i hi
    exact integrable_dirac.smul_measure (by simp)
  · change (∑ i∈P,(a i-b i)^2)/(P.card:ℝ)=
      ∫ p,(p.1-p.2)^2 ∂(J : Measure (ℝ×ℝ))
    unfold J prattUniformFiniteMark
    rw [pratt_label_finite_atomic_probability_integral]
    simp

/-- The actual prime-prefix probability law of a mark; the value outside
nonempty prefixes is immaterial because every sufficiently large prefix
is nonempty. -/
def prattUniformActualPrimeMark (f : ℕ→ℝ) (u : ℝ) : ProbabilityMeasure ℝ :=
  if h : 0<(prattLabelExpPrimeCut u).card then
    prattUniformFiniteMark (prattLabelExpPrimeCut u) h f
  else ⟨Measure.dirac 0,inferInstance⟩

theorem pratt_uniform_actual_prime_depth_W₂_transfer (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) (limit : Measure ℝ)
    (nonempty : ∀ᶠ u : ℝ in atTop,
      (prattQuadraticCouplingCosts (prattUniformActualPrimeMark
          (prattLabelNormalizedPathLength (∑' q,c q)) u : Measure ℝ) limit).Nonempty)
    (conv : Tendsto (fun u : ℝ=>prattSquaredW₂
      (prattUniformActualPrimeMark (prattLabelNormalizedPathLength (∑' q,c q)) u : Measure ℝ) limit)
        atTop (𝓝 0)) :
    Tendsto (fun u : ℝ=>prattSquaredW₂ (prattUniformActualPrimeMark prattLabelCenteredDepth u : Measure ℝ)
      limit) atTop (𝓝 0) := by
  let G := prattLabelNormalizedPathLength (∑' q,c q)
  let D := prattLabelCenteredDepth
  let C (u : ℝ) := (∑ p∈prattLabelExpPrimeCut u,(G p-D p)^2)/((prattLabelExpPrimeCut u).card:ℝ)
  let Nu (u : ℝ) : Measure ℝ := prattUniformActualPrimeMark G u
  let Mu (u : ℝ) : Measure ℝ := prattUniformActualPrimeMark D u
  have hC : Tendsto C atTop (𝓝 0) := pratt_labels_depth_true_centering_l2 H c hTc hc
  have hFinal : Tendsto (fun u=>2*(C u+prattSquaredW₂ (Nu u) limit)) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hC.add conv).const_mul (2:ℝ)
  change Tendsto (fun u=>prattSquaredW₂ (Mu u) limit) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFinal
    (Eventually.of_forall (fun u=>?_) ) ?_
  · change 0≤sInf (prattQuadraticCouplingCosts (Mu u) limit)
    apply Real.sInf_nonneg
    intro r hr
    obtain ⟨η,_,_,_,_,rfl⟩ := hr
    exact integral_nonneg (fun _=>sq_nonneg _)
  · filter_upwards [nonempty,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (4:ℝ)] with u hn hCount hu
    have hPos : 0<(prattLabelExpPrimeCut u).card := by
      have R : (0:ℝ)<((prattLabelExpPrimeCut u).card:ℝ) :=
        (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hCount
      exact_mod_cast R
    have E : C u ∈ prattQuadraticCouplingCosts (Mu u) (Nu u) := by
      change C u ∈ prattQuadraticCouplingCosts
        (prattUniformActualPrimeMark D u : Measure ℝ) (prattUniformActualPrimeMark G u : Measure ℝ)
      unfold prattUniformActualPrimeMark
      rw [dif_pos hPos,dif_pos hPos]
      have S := pratt_uniform_same_samples_cost_mem (prattLabelExpPrimeCut u) hPos D G
      have FX (i : ℕ) : (D i-G i)^2=(G i-D i)^2 := by ring
      simpa only [C,FX] using S
    exact (pratt_squared_W₂_le_two_add (Mu u) (Nu u) limit ⟨_,E⟩ hn).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add_right (csInf_le (pratt_costs_bddBelow (Mu u) (Nu u)) E) _) (by norm_num))

end
end Pratt

#print axioms Pratt.pratt_uniform_same_samples_cost_mem
#print axioms Pratt.pratt_uniform_actual_prime_depth_W₂_transfer
