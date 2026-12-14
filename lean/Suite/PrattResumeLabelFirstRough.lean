import Suite.PrattResumeLabelFirstPrefixHalf

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_first_prefix_rough (N : ℕ) (hN : 1≤N) (f : ℕ→ℝ)
    (hf : ∀ q,q.Prime→|f q|≤Real.log (q:ℝ)) :
    |prattLabelFirstPrefix N f|≤(N:ℝ)*Real.log (N:ℝ) := by
  unfold prattLabelFirstPrefix
  have h0 : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun _=>Real.log (N:ℝ))
    (fun p hp=>?_)).trans ?_)
  · obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hp
    exact (pratt_label_child_at_prime_log_bound p hp f hf).trans
      (Real.log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast (Finset.mem_Icc.mp hI).2))
  · have H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime (Finset.Icc 1 N))
      (f:=fun _=>Real.log (N:ℝ)) (fun _ _ _=>h0)
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      using H

theorem pratt_label_prime_child_model_rough (N : ℕ) (hN : 0<N) (f : ℕ→ℝ)
    (hf : ∀ q,q.Prime→|f q|≤Real.log (q:ℝ)) :
    |prattLabelPrimeChildModel N f|≤2*(Real.log (N:ℝ)+4*Real.log 2) := by
  unfold prattLabelPrimeChildModel
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (s:=(Finset.Icc 1 N).filter Nat.Prime) (f:=fun q=>|f q/((q:ℝ)-1)|)
    (g:=fun q=>2*(Real.log (q:ℝ)/(q:ℝ))) (fun q hq=>?_)).trans ?_)
  · have hp := (Finset.mem_filter.mp hq).2
    have hq₂ : (2:ℝ)≤q := by exact_mod_cast hp.two_le
    have hq₁ : (0:ℝ)<(q:ℝ)-1 := by linarith
    have hlog := Real.log_nonneg (show (1:ℝ)≤q by linarith)
    change |f q/((q:ℝ)-1)|≤2*(Real.log (q:ℝ)/(q:ℝ))
    rw [abs_div,abs_of_pos hq₁]
    refine (div_le_div_of_nonneg_right (hf q hp) hq₁.le).trans ?_
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hq₁ (by linarith : (0:ℝ)<q)).mpr
    nlinarith only [mul_nonneg hlog (show 0≤(q:ℝ)-2 by linarith)]
  · rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pratt_label_prime_log_prefix_mertens N hN).2 (by norm_num)

#print axioms pratt_label_first_prefix_rough
#print axioms pratt_label_prime_child_model_rough
end
end Pratt
