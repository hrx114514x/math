import Suite.FranklV10MaskedPriorityTheorem

namespace FranklV10MaskedPriorityMeasurable
open Set Finset MeasureTheory FranklV10MaskedConstants FranklV10MaskedConcreteChain
open FranklV10MaskedWorld FranklV10MaskedOrderedBenchmark FranklV10MaskedOrderedThreshold FranklV10MaskedPriorityTheorem
open FranklV10MaskedFixedThresholdBound FranklV10MaskedFixedThresholdLaw FranklV10MaskedThresholdActual
open FranklV10MaskedThresholdProbability
noncomputable section
variable {U V K Ω E : Type*} {n : ℕ} [MeasurableSpace K]

theorem integrable_comp_finite [MeasurableSpace Ω] [MeasurableSpace E] [Fintype E]
    [MeasurableSingletonClass E] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ord : Ω→E) (hord : Measurable ord) (f : E→ℝ) : Integrable (fun u => f (ord u)) μ := by
  let B := ∑ e : E,|f e|
  have hm : Measurable (fun u => f (ord u)) := (measurable_of_finite f).comp hord
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  exact ae_of_all μ (fun u => by
    simp only [Real.norm_eq_abs]
    exact single_le_sum (fun e _ => abs_nonneg (f e)) (mem_univ (ord u)))

theorem fixed_order_cost_integrable (μ : Measure K) [IsProbabilityMeasure μ]
    (X : Words U) (Y : Words V) (e : Fin n≃Fin n) (b₀ : K→ℝ)
    (hM : Measurable b₀) (hb₀ : ∀ k,0≤b₀ k) :
    Integrable (priorityC X Y (fun _ => e) b₀) (Measure.pi fun _ => μ) := by
  let μP := Measure.pi (fun _ : Fin n => μ)
  let X' := permWords X e
  let Y' := permWords Y e
  let cost := fun i : Fin n => FranklV10MaskedSubsetSharp.informationWith Y'.support Y'.mass
    (fun (v : V) (j : Fin n) => Y'.bit v j) (Finset.univ.erase i) i
  let m := fun i a => prefixMass X'.support X'.mass X'.bit i a
  let x := fun i a => nextForecast X'.support X'.mass X'.bit i a
  let F := fun (i : Fin n) (a : History i) (u : Fin n→K) => max (x i a-b₀ (u (e i))) 0
  have hF (i : Fin n) (a : History i) : Integrable (F i a) μP := by
    have hm : Measurable (F i a) :=
      (measurable_const.sub (hM.comp (measurable_pi_apply (e i)))).max measurable_const
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all μP (fun u => by
      have hx : x i a≤1 := (nextForecast_unit X'.support X'.mass X'.bit X'.nn i a).2
      have h : 0≤F i a u := le_max_right _ _
      rw [Real.norm_eq_abs,abs_of_nonneg h]
      exact max_le (by linarith [hb₀ (u (e i))]) zero_le_one)
  have hc : Integrable (fun u => ∑ i : Fin n,cost i*(∑ a : History i,m i a*F i a u)) μP :=
    integrable_finset_sum _ (fun i _ => (integrable_finset_sum _ (fun a _ => (hF i a).const_mul (m i a))).const_mul (cost i))
  have he : priorityC X Y (fun _ => e) b₀ = fun u => ∑ i : Fin n,cost i*(∑ a : History i,m i a*F i a u) := by
    funext u
    unfold priorityC comparisonCost
    dsimp only
    simp only [thresholdSchedule_fin]
    rfl
  rw [he]
  exact hc

section
variable [MeasurableSpace (Fin n≃Fin n)] [MeasurableSingletonClass (Fin n≃Fin n)]

theorem measurable_order_cost_integrable (μ : Measure K) [IsProbabilityMeasure μ]
    (X : Words U) (Y : Words V) (ord : (Fin n→K)→Fin n≃Fin n) (hord : Measurable ord)
    (b₀ : K→ℝ) (hM : Measurable b₀) (hb₀ : ∀ k,0≤b₀ k) :
    Integrable (priorityC X Y ord b₀) (Measure.pi fun _ => μ) := by
  classical
  let G := fun (e : Fin n≃Fin n) => priorityC X Y (fun _ => e) b₀
  let A := fun (e : Fin n≃Fin n) => {u | ord u=e}
  have hA (e : Fin n≃Fin n) : MeasurableSet (A e) :=
    hord (measurableSet_singleton e)
  have hh (e : Fin n≃Fin n) : Integrable ((A e).indicator (G e)) (Measure.pi fun _ => μ) :=
    (fixed_order_cost_integrable μ X Y e b₀ hM hb₀).indicator (hA e)
  have hF := integrable_finset_sum Finset.univ (fun e _ => hh e)
  have he : priorityC X Y ord b₀=fun u => ∑ e : Fin n≃Fin n,(A e).indicator (G e) u := by
    funext u
    rw [sum_eq_single (ord u)]
    · rw [indicator_of_mem (a := u) (show u∈A (ord u) from rfl)]
      rfl
    · intro e _ hne
      rw [Set.indicator_of_not_mem (a := u) (show u∉A e from Ne.symm hne)]
    · simp
  rw [he]
  exact hF

/-- The full priority comparison for any genuinely measurable order
selector. Integrability of the actual order statistics follows from
finite order space and bounded thresholds, with no extra hypotheses. -/
theorem measurable_integrated_ordered_mask_bound (μ : Measure K) [IsProbabilityMeasure μ]
    (X : Words U) (Y : Words V)
    (ord : (Fin n→K)→Fin n≃Fin n) (hord : Measurable ord)
    (b₀ : K→ℝ) {s t a b : ℝ}
    (hM : Measurable b₀) (hb₀ : ∀ k,0≤b₀ k) (hb₁ : ∀ k,b₀ k≤1)
    (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1)
    (hs : ∀ i : Fin n,FranklV10MaskedInfoLocal.siteRate X.support X.mass X.bit i=s)
    (ht : ∀ i : Fin n,FranklV10MaskedInfoLocal.siteRate Y.support Y.mass Y.bit i=t) :
    let μP := Measure.pi (fun _ : Fin n => μ)
    let β := ∫ k,b₀ k ∂μ
    (∫ u,priorityG X Y ord u ∂μP)+maskC a b*max
      (s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n)-
        benchmarkDeficit Y (fun _ : Fin n => β)-
        (∫ u,priorityA X Y ord a b u ∂μP)-
        (∫ u,priorityB X Y ord b u ∂μP)-
        (∫ u,priorityC X Y ord b₀ u ∂μP)) 0≤outEntropy X Y n := by
  let μP := Measure.pi (fun _ : Fin n => μ)
  apply integrated_ordered_mask_bound μ X Y n ord b₀ hM hb₀ hb₁ ha ha' hb hb' hs ht
  · exact integrable_comp_finite μP ord hord (fun e => base (permWords X e) (permWords Y e) n)
  · exact integrable_comp_finite μP ord hord (fun e => softLoss (permWords X e) (permWords Y e) n a b)
  · exact integrable_comp_finite μP ord hord (fun e => tail (permWords X e) (permWords Y e) n b)
  · exact measurable_order_cost_integrable μ X Y ord hord b₀ hM hb₀

end
end
end FranklV10MaskedPriorityMeasurable
#print axioms FranklV10MaskedPriorityMeasurable.measurable_integrated_ordered_mask_bound
