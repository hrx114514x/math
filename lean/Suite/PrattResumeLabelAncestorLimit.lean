import Suite.PrattResumeLabelAncestorRatio
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem pratt_label_unscaled_mean_norm (c : ℕ→ℝ)
    (h : Tendsto (fun u : ℝ=>
      (∑ p∈prattLabelExpPrimeCut u,|Real.log u*prattLabelRelativeNorm c p-2|)/
        ((prattLabelExpPrimeCut u).card:ℝ)) atTop (𝓝 0))
    (hP : ∀ᶠ u : ℝ in atTop,0<(prattLabelExpPrimeCut u).card) :
    Tendsto (fun u : ℝ=>
      (∑ p∈prattLabelExpPrimeCut u,prattLabelRelativeNorm c p)/
        ((prattLabelExpPrimeCut u).card:ℝ)) atTop (𝓝 0) := by
  have hT : Tendsto (fun u:ℝ=>3/Real.log u) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul 3
  apply squeeze_zero' (g:=fun u:ℝ=>3/Real.log u) _ _ hT
  · exact Eventually.of_forall (fun u=>div_nonneg
      (Finset.sum_nonneg (fun p hp=>tsum_nonneg (fun q=>abs_nonneg _))) (Nat.cast_nonneg _))
  · filter_upwards [h.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)),
      hP,eventually_ge_atTop (2:ℝ)] with u h hP hu
    let P := prattLabelExpPrimeCut u
    have hPC : 0<(P.card:ℝ) := by exact_mod_cast hP
    have hL : 0<Real.log u := Real.log_pos (by linarith)
    have hT : (∑ p∈P,Real.log u*prattLabelRelativeNorm c p)≤3*(P.card:ℝ) := by
      have hB := (div_lt_iff₀ hPC).mp h
      calc
        _ ≤ ∑ p∈P,(2+|Real.log u*prattLabelRelativeNorm c p-2|) :=
          Finset.sum_le_sum (fun p hp=>by linarith only [le_abs_self (Real.log u*prattLabelRelativeNorm c p-2)])
        _ ≤ _ := by
          rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
          linarith
    change (∑ p∈P,prattLabelRelativeNorm c p)/(P.card:ℝ)≤_
    apply (div_le_iff₀ hPC).mpr
    apply (mul_le_mul_left hL).mp
    rw [←Finset.mul_sum] at hT
    calc
      _ ≤ 3*(P.card:ℝ) := hT
      _ = _ := by field_simp [hL.ne']

theorem pratt_label_ancestor_mean_limit (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hc : ∀ q,0≤c q) (hCs : Summable c) (hC : 0<(∑' q,c q))
    (h : Tendsto (fun u : ℝ=>
      (∑ p∈prattLabelExpPrimeCut u,|Real.log u*prattLabelRelativeNorm c p-2|)/
        ((prattLabelExpPrimeCut u).card:ℝ)) atTop (𝓝 0))
    (q : ℕ) (w : List ℕ) (hw : prattLabelUpWord q w) :
    Tendsto (fun u : ℝ=>
      (∑ p∈prattLabelExpPrimeCut u,
        |prattLabelAncestorProbability p q w-c (w.getLastD q)/(∑' r,c r)|)/
        ((prattLabelExpPrimeCut u).card:ℝ)) atTop (𝓝 0) := by
  have hPop : ∀ᶠ u : ℝ in atTop,0<(prattLabelExpPrimeCut u).card := by
    filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u hN hu
    exact Nat.cast_pos.mp ((show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN)
  have h0 := pratt_label_unscaled_mean_norm c h hPop
  let R := 2/(∑' r,c r)
  have hT : Tendsto (fun u : ℝ=>R*((∑ p∈prattLabelExpPrimeCut u,prattLabelRelativeNorm c p)/
      ((prattLabelExpPrimeCut u).card:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul R
  apply squeeze_zero' (g:=fun u : ℝ=>R*((∑ p∈prattLabelExpPrimeCut u,prattLabelRelativeNorm c p)/
      ((prattLabelExpPrimeCut u).card:ℝ))) _ _ hT
  · exact Eventually.of_forall (fun u=>div_nonneg
      (Finset.sum_nonneg (fun p hp=>abs_nonneg _)) (Nat.cast_nonneg _))
  · exact Eventually.of_forall (fun u=>by
      dsimp only
      rw [←mul_div_assoc,Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro p hp
      have hh := pratt_label_actual_ancestor_error c hc hCs hC p q (Finset.mem_filter.mp hp).2 w hw
      refine hh.trans_eq ?_
      unfold R
      ring)

#print axioms pratt_label_unscaled_mean_norm
#print axioms pratt_label_ancestor_mean_limit
end
end Pratt
