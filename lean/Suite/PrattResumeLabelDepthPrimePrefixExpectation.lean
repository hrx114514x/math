import Suite.PrattResumeLabelDepthActualSampleRecursion
import Suite.PrattResumeLabelDepthUncutSampleLimit
import Suite.PrattResumeLabelDepthResidualLimit
import Suite.PrattResumeLabelDepthActualRootMarkLaw
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelObservedMarkBCF (k : ℕ) (F : ℝ →ᵇ ℝ) :
    (Fin k → PrattMarkSpace) →ᵇ ℝ :=
  F.compContinuous ⟨prattLabelObservedMarkValue k, pratt_label_observed_mark_continuous k⟩

theorem pratt_label_actual_uncut_value_eq (B : ℕ → ℝ) (k : ℕ) (u : ℝ) (hu : 0<u) (F : ℝ→ᵇℝ) :
    prattLabelActualSampleFullMean B k u F = prattLabelUncutMarkedSamplingMean B k u
      (prattLabelObservedMarkBCF k F) := by
  unfold prattLabelActualSampleFullMean prattLabelUncutMarkedSamplingMean
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro f _
  let x : Fin k → PrattMarkSpace := fun i => (prattLabelMarkedLawPosition u (f i).val, B (f i).val)
  have hx (i) : (x i).1.val=prattLabelTupleMass u f i :=
    pratt_label_marked_law_position_exact u hu (f i).property
  congr 1
  change F _ = F (1+∑ i,(x i).1.val*(Real.log (x i).1.val+(x i).2))
  congr 1
  simp_rw [hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ * (B _ + Real.log _) = _ * (Real.log _ + B _)
  rw [add_comm (B (f i).val)]

theorem pratt_label_actual_uncut_residual_eq (B : ℕ → ℝ) (k : ℕ) (u : ℝ) (hu : 0<u) :
    prattLabelActualSampleResidual k u = prattLabelUncutMarkedSamplingMean B k u
      (prattLabelSampleResidualBCF k) := by
  unfold prattLabelActualSampleResidual prattLabelUncutMarkedSamplingMean
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro f _
  let x : Fin k → PrattMarkSpace := fun i => (prattLabelMarkedLawPosition u (f i).val, B (f i).val)
  have hx (i) : (x i).1.val=prattLabelTupleMass u f i :=
    pratt_label_marked_law_position_exact u hu (f i).property
  congr 1
  change 1-∑ i,prattLabelTupleMass u f i = 1-∑ i,(x i).1.val
  simp_rw [hx]

theorem pratt_label_cutoff_tail_factor_zero :
    Tendsto (fun δ : ℝ => δ*(1+|Real.log δ|)) (𝓝[>] 0) (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ=>x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₂ : Tendsto (fun x : ℝ=>|x*Real.log x|) (𝓝[>] 0) (𝓝 0) := by
    have hh := (Real.continuous_mul_log.continuousAt (x:=0)).abs
    simpa only [zero_mul,abs_zero] using hh.tendsto.mono_left nhdsWithin_le_nhds
  have h₃ : Tendsto (fun x : ℝ => x + |x*Real.log x|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using h₁.add h₂
  apply h₃.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hp : 0<δ := hδ
  rw [abs_mul,abs_of_pos hp,mul_add,mul_one]

/-- Prime side of the limiting recurrence, assuming the fixed-length sample
weak limits already identified as conditional GEM prefixes. -/
theorem pratt_label_actual_root_prefix_expectations (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u => prattLabelMass u q) atTop (𝓝 (c q))) (hc : 0<∑' q,c q)
    (u : ℕ→ℝ) (hu : Tendsto u atTop atTop) (η : ProbabilityMeasure ℝ)
    (F : PrattBoundedSmoothTest)
    (L R : ℕ→ℝ)
    (hη : let B := prattLabelNormalizedPathLength (∑' q,c q)
          Tendsto (prattActualRootMarkLaw B ∘ u) atTop (𝓝 η))
    (hRows : ∀ k, ∀ᶠ n in atTop,
      let Q := prattLabelExpPrimeCut (u n)
      let T := prattLabelActualDistinctSamples (u n) k
      0<Q.card ∧ (∀ p∈Q,∀ f∈T p,0≤prattLabelTupleSamplingWeight (u n) f) ∧
      (∀ p∈Q,(∑ f∈T p,prattLabelTupleSamplingWeight (u n) f)≤1))
    (hM : ∀ k,Tendsto (fun n=>prattLabelActualSampleMass k (u n)) atTop (𝓝 1))
    (hL : ∀ k,Tendsto (fun n=>prattLabelActualSampleFullMean
      (prattLabelNormalizedPathLength (∑' q,c q)) k (u n) F.f) atTop (𝓝 (L k)))
    (hR : ∀ k,Tendsto (fun n=>prattLabelActualSampleResidual k (u n)) atTop (𝓝 (R k)))
    (hR₀ : Tendsto R atTop (𝓝 0)) :
    Tendsto L atTop (𝓝 (∫ z,F.f z ∂(η : Measure ℝ))) := by
  let B := prattLabelNormalizedPathLength (∑' q,c q)
  obtain ⟨C,hC⟩:=F.bound
  have hC₀ : 0≤C := (abs_nonneg _).trans (hC 0)
  let Fc : ℝ→ᵇℝ := BoundedContinuousFunction.mkOfBound ⟨F.f,F.cont⟩ (2*C)
    (fun x y=>by rw [Real.dist_eq]; exact (abs_sub _ _).trans ((add_le_add (hC _) (hC _)).trans_eq (by ring)))
  obtain ⟨K,hK,hSmall⟩ := pratt_labels_depth_small_child_mark_tail H c hTc hc
  obtain ⟨E,hE,hEnt⟩ := pratt_labels_depth_small_child_entropy_tail H
  have hRec := (pratt_labels_depth_marked_root_error_l1 H c hTc hc).comp hu
  apply pratt_label_residual_truncation_limit _ L R (fun δ=>δ*(1+|Real.log δ|))
    ((2*C+1)*(K+E)) (2*C) (by positivity) (by positivity) hR₀ pratt_label_cutoff_tail_factor_zero
  intro k δ hδ hδ'
  have hRoot : Tendsto (fun n=>prattLabelDepthAvg (u n) (fun p=>F.f (B p))) atTop
      (𝓝 (∫ z,F.f z ∂(η : Measure ℝ))) := by
    have hj := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hη Fc
    apply hj.congr'
    filter_upwards [hRows k] with n hn
    exact pratt_actual_root_mark_law_integral B (u n) (Finset.card_pos.mp hn.1) _
  let Rec (n : ℕ) := prattLabelDepthAvg (u n) (fun p => |B p-
    (1+(∑ q∈children p,prattLabelChildMass (u n) q*B q)+
      (∑ q∈children p,prattLabelChildMass (u n) q*Real.log (prattLabelChildMass (u n) q)))|)
  let S := δ*(1+|Real.log δ|)
  have ht₀ : Tendsto Rec atTop (𝓝 0) := hRec
  have hRight : Tendsto (fun n=>(2*C+1)*(Rec n+(K+E)*S) +
      C*(1-prattLabelActualSampleMass k (u n)) +
        (2*C/δ)*prattLabelActualSampleResidual k (u n))
      atTop (𝓝 ((2*C+1)*(K+E)*S+(2*C/δ)*R k)) := by
    have hConst (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    have H₀ := (((ht₀.add (hConst ((K+E)*S))).const_mul (2*C+1)).add
      (((hConst 1).sub (hM k)).const_mul C)).add ((hR k).const_mul (2*C/δ))
    simpa only [zero_add,sub_self,mul_zero,add_zero,mul_assoc] using H₀
  apply le_of_tendsto_of_tendsto (hRoot.sub (hL k)).abs hRight
  filter_upwards [hRows k, hu.eventually (eventually_gt_atTop (0:ℝ)),
    hu.eventually (hSmall δ hδ hδ'),hu.eventually (hEnt δ hδ hδ')] with n hN hU hs ht
  have hW (p : ℕ) (hp : p∈prattLabelExpPrimeCut (u n)) :
      (∑ q∈children p,prattLabelChildMass (u n) q)≤1 := by
    obtain ⟨hpI,hpP⟩:=Finset.mem_filter.mp hp
    have hpR := (Nat.le_floor_iff (Real.exp_pos (u n)).le).mp (Finset.mem_Icc.mp hpI).2
    have hp₀ : (0:ℝ)<p := by exact_mod_cast hpP.pos
    exact (pratt_label_depth_actual_child_subprobability p hpP (u n) hU
      (by simpa only [Real.log_exp] using Real.log_le_log hp₀ hpR)).2
  have he := pratt_label_actual_sample_root_truncation B k (u n) hU δ hδ F C hC hN.1 hN.2.1 hN.2.2 hW
  apply he.trans
  have hTail : prattLabelDepthAvg (u n) (fun p =>
      ∑ q∈(children p).filter (fun q => prattLabelChildMass (u n) q≤δ),
        prattLabelChildMass (u n) q*(|B q|+|Real.log (prattLabelChildMass (u n) q)|))≤(K+E)*S := by
    unfold prattLabelDepthAvg
    simp_rw [mul_add,Finset.sum_add_distrib,add_div]
    have hds : δ≤S := by
      unfold S
      exact le_mul_of_one_le_right hδ.le (by linarith only [abs_nonneg (Real.log δ)])
    have hs' := hs.trans (mul_le_mul_of_nonneg_left hds hK.le)
    have ht' : _≤E*S := ht.trans_eq (mul_assoc _ _ _)
    exact (add_le_add hs' ht').trans_eq ((add_mul _ _ _).symm)
  exact add_le_add_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hTail _) (by linarith only [hC₀])) _) _

#print axioms pratt_label_actual_root_prefix_expectations
end
end Pratt
