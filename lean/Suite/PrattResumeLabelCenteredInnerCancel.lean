import Suite.PrattResumeLabelCenteredCancel
import Suite.PrattResumeLabelCenteredBaseMoment
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_labels_centered_integer_cancellation (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (g : ℕ→ℝ) (c : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→
      Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
      ∀ n : ℕ, |prattLabelPrimeChildModel n (prattLabelCentered g c)|≤
        K*(1+Real.log (n:ℝ))^(1-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_centered_cancellation_source H a ha ha'
  let C := 2/Real.log 2+8
  let B := 4*C*Real.exp 4
  have hC : 0<C := by unfold C; positivity
  have hB : 0<B := by unfold B; positivity
  have hExp : 0≤1-a := by linarith
  refine ⟨K+B,by positivity,?_⟩
  intro g c hg hc hcT n
  obtain ⟨c',hc',hT,HC⟩:=HK g hg
  have he : c'=c := tendsto_nhds_unique hT hcT
  subst c'
  by_cases hn : 4≤Real.log (n:ℝ)
  · have hn₀ : 0<(n:ℝ) := by
      by_contra! hh
      have hN : (n:ℝ)=0 := le_antisymm hh (Nat.cast_nonneg _)
      rw [hN,Real.log_zero] at hn
      norm_num at hn
    have hh := HC (Real.log (n:ℝ)) hn
    rw [Real.exp_log hn₀,Nat.floor_natCast] at hh
    refine hh.trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    exact Real.rpow_le_rpow (by linarith) (by linarith) hExp
  · have hLn : 0≤Real.log (n:ℝ) := by
      by_cases h : n=0
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
    have hN : (n:ℝ)≤Real.exp 4 := by
      by_cases h : n=0
      · simp [h,Real.exp_nonneg]
      · rw [←Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero h : (0:ℝ)<n)]
        exact Real.exp_le_exp.mpr (le_of_not_ge hn)
    let P := (Finset.Icc 1 n).filter Nat.Prime
    let Y := prattLabelCentered g c
    have hCard : (P.card:ℝ)≤(n:ℝ) := by
      have hh := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 1 n))
      exact_mod_cast (hh.trans (by simp))
    change |∑ q∈P,Y q/((q:ℝ)-1)|≤_
    calc
      _ ≤ ∑ q∈P,|Y q/((q:ℝ)-1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q∈P,4*C := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hQi,hQp⟩:=Finset.mem_filter.mp hq
        have h₂ : 2≤(q:ℝ) := by exact_mod_cast hQp.two_le
        have hQL : Real.log (q:ℝ)≤4 :=
          (Real.log_le_log (by linarith) (by exact_mod_cast (Finset.mem_Icc.mp hQi).2)).trans
            (le_of_not_ge hn)
        rw [abs_div,abs_of_nonneg (show (0:ℝ)≤(q:ℝ)-1 by linarith)]
        apply (div_le_iff₀ (show (0:ℝ)<(q:ℝ)-1 by linarith)).mpr
        have hh := (pratt_label_centered_actual_pointwise g c hg hc q hQp).trans
          (mul_le_mul_of_nonneg_left hQL hC.le)
        change |Y q|≤C*4 at hh
        exact hh.trans (by nlinarith only [mul_nonneg hC.le (show (0:ℝ)≤(q:ℝ)-2 by linarith)])
      _ ≤ B := by
        rw [Finset.sum_const,nsmul_eq_mul]
        unfold B
        exact (mul_le_mul_of_nonneg_right (hCard.trans hN) (by positivity)).trans_eq (by ring)
      _ ≤ _ := by
        have hR := Real.one_le_rpow (show 1≤1+Real.log (n:ℝ) by linarith) hExp
        calc
          B ≤ K+B := le_add_of_nonneg_left hK.le
          _ ≤ (K+B)*(1+Real.log (n:ℝ))^(1-a) := le_mul_of_one_le_right (by positivity) hR

#print axioms pratt_labels_centered_integer_cancellation
end
end Pratt
