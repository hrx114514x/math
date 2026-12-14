import Suite.PrattResumeLabelDepthActualRootMarkLaw
import Suite.PrattResumeLabelDepthScalarTransfer
import Suite.PrattResumeArctanSeparates

namespace Pratt
open Set MeasureTheory Filter
open scoped Topology BigOperators Classical BoundedContinuousFunction
noncomputable section

private theorem arctan_abs_sub_le (x y : ℝ) :
    |Real.arctan x-Real.arctan y|≤|x-y| := by
  suffices H : ∀ a b : ℝ, a≤b → Real.arctan b-Real.arctan a≤b-a by
    rcases le_total x y with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.arctan_le_arctan e)),abs_of_nonpos (sub_nonpos.mpr e)]
      linarith only [H x y e]
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.arctan_le_arctan e)),abs_of_nonneg (sub_nonneg.mpr e)]
      exact H y x e
  intro a b h
  rcases eq_or_lt_of_le h with rfl|h
  · simp
  obtain ⟨z,_,E⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun w => 1/(1+w^2)) h
    Real.continuous_arctan.continuousOn (fun z _=>Real.hasDerivAt_arctan z)
  have H : (1:ℝ)/(1+z^2)≤1 := (div_le_iff₀ (by positivity : 0<1+z^2)).2 (by nlinarith)
  rw [E] at H
  exact (div_le_iff₀ (sub_pos.mpr h)).1 H |>.trans_eq (one_mul _)

private def arctanProbe (b a : ℝ) : ℝ→ᵇℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x=>Real.arctan (b+a*x))
    (Real.continuous_arctan.comp (continuous_const.add (continuous_const.mul continuous_id)))
    (Real.pi/2) (fun x=>by
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩)

private theorem empirical_test_bound {I : Type*} (P : Finset I) (h : (0:ℝ)<P.card)
    (D G : I→ℝ) (f : ℝ→ℝ) (a : ℝ) (ha : 0≤a)
    (L : ∀ x y,|f x-f y|≤a*|x-y|) :
    |(∑ i∈P,f (D i))/(P.card:ℝ)-(∑ i∈P,f (G i))/(P.card:ℝ)|≤
      a*Real.sqrt ((∑ i∈P,(D i-G i)^2)/(P.card:ℝ)) := by
  let N := (P.card:ℝ)
  let X (i : I) := |D i-G i|
  have H : (∑ i∈P,X i)/N≤ Real.sqrt ((∑ i∈P,(D i-G i)^2)/N) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    have C := Finset.sum_mul_sq_le_sq_mul_sq P X (fun _=>(1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,X,sq_abs] at C
    change (∑ i∈P,X i)^2≤(∑ i∈P,(D i-G i)^2)*N at C
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos h _)).2
    rw [show (∑ i∈P,(D i-G i)^2)/N*N^2=(∑ i∈P,(D i-G i)^2)*N by
      field_simp [ne_of_gt h] <;> ring]
    exact C
  rw [←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos h]
  calc
    _ ≤ (∑ i∈P, |f (D i)-f (G i)|)/N :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) h.le
    _ ≤ (∑ i∈P, a*X i)/N :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _=>L _ _)) h.le
    _ = a*((∑ i∈P,X i)/N) := by rw [←Finset.mul_sum,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left H ha

/-- Weak convergence of the true centered average depth from that of the
normalized path statistic, not from an assumed weak-to-W₂ theorem. -/
theorem pratt_labels_actual_centered_depth_weak_of_normalized (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) (limit : ProbabilityMeasure ℝ) (K : ℝ) (hK : 0≤K)
    (mom : ∀ᶠ u in atTop, prattLabelDepthMeanSquare prattLabelCenteredDepth u≤K)
    (conv : Tendsto (prattActualRootMarkLaw (prattLabelNormalizedPathLength (∑' q,c q)))
      atTop (𝓝 limit)) :
    Tendsto (prattActualRootMarkLaw prattLabelCenteredDepth) atTop (𝓝 limit) := by
  let A := prattLabelCenteredDepth
  let B := prattLabelNormalizedPathLength (∑' q,c q)
  let C (u : ℝ) := (∑ p∈prattLabelExpPrimeCut u,(B p-A p)^2)/((prattLabelExpPrimeCut u).card:ℝ)
  have hC : Tendsto C atTop (𝓝 0) := pratt_labels_depth_true_centering_l2 H c hTc hc
  have hProbe (b a : ℝ) (ha : 0<a) :
      Tendsto (fun u=>∫ x,arctanProbe b a x ∂(prattActualRootMarkLaw A u:Measure ℝ))
        atTop (𝓝 (∫ x,arctanProbe b a x ∂(limit:Measure ℝ))) := by
    let F := arctanProbe b a
    have L (x y : ℝ) : |F x-F y|≤a*|x-y| := by
      change |Real.arctan (b+a*x)-Real.arctan (b+a*y)|≤_
      refine (arctan_abs_sub_le _ _).trans ?_
      rw [show (b+a*x)-(b+a*y)=a*(x-y) by ring,abs_mul,abs_of_pos ha]
    have hV : Tendsto (fun u=>a*Real.sqrt (C u)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero,mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hC).const_mul a
    have hD : Tendsto (fun u=>
         (∫ x,F x ∂(prattActualRootMarkLaw A u:Measure ℝ))-
           (∫ x,F x ∂(prattActualRootMarkLaw B u:Measure ℝ))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV
        (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
      filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (4:ℝ)] with u hnu hu
      have hN : (0:ℝ)<(prattLabelExpPrimeCut u).card :=
        (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hnu
      have hE : (prattLabelExpPrimeCut u).Nonempty :=
        Finset.card_pos.mp (by exact_mod_cast hN)
      rw [pratt_actual_root_mark_law_integral A u hE,
        pratt_actual_root_mark_law_integral B u hE,Real.norm_eq_abs]
      have Hx := empirical_test_bound (prattLabelExpPrimeCut u) hN A B F a ha.le L
      have S (p : ℕ) : (A p-B p)^2=(B p-A p)^2 := by ring
      simpa only [S,C] using Hx
    have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp conv F
    change Tendsto (fun u=>∫ x,F x ∂(prattActualRootMarkLaw B u:Measure ℝ)) atTop
      (𝓝 (∫ x,F x ∂(limit:Measure ℝ))) at t
    simpa only [F,sub_add_cancel,zero_add] using hD.add t
  apply Filter.tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨m,hm,ν,hn⟩ := pratt_actual_root_mark_law_subsequence H A K hK mom s hs
  have N : ν=limit := by
    apply ProbabilityMeasure.toMeasure_injective
    apply pratt_arctan_affine_separates
    intro b a ha
    let F := arctanProbe b a
    have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hn F
    have e := (hProbe b a ha).comp (hs.comp hm.tendsto_atTop)
    exact tendsto_nhds_unique t e
  exact ⟨m,N ▸ hn⟩

end
end Pratt

#print axioms Pratt.pratt_labels_actual_centered_depth_weak_of_normalized
