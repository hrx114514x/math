import Suite.PrattResumeLabelSharpTailAllEps
import Suite.PrattResumeLabelWeightedTailSummable

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section

/-- The actual limiting root-model discrepancy is absolutely summable
even with log(q)^(5/4) weight, as needed by the Markov replacement. -/
theorem pratt_labels_log_weighted_discrepancy (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ, (∀ q,0≤c q) ∧ (∀ q,¬q.Prime→c q=0) ∧ Summable c ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      Summable (fun q=>|c q-prattLabelRootModel q| *(Real.log (q:ℝ))^(5/4:ℝ)) := by
  obtain ⟨c,hC,hP,hSum,hTc,_,hT⟩:=pratt_labels_sharp_tail_all_eps H
  refine ⟨c,hC,hP,hSum,hTc,?_⟩
  obtain ⟨K,hK,HK⟩:=hT (1/8) (by norm_num)
  let f (q : ℕ) := |c q-prattLabelRootModel q|
  let x (q : ℕ) := Real.log (q:ℝ)/4
  have hf : Summable f := (hSum.sub pratt_label_root_model_summable).abs
  have hX (q : ℕ) : 0≤x q := div_nonneg (Real.log_natCast_nonneg _) (by norm_num)
  have hTail (T : ℝ) (hT₁ : 1≤T) :
      (∑' q : ℕ, if T<x q then f q else 0)≤(K*(4:ℝ)^(-(11/8):ℝ))*T^(-(11/8):ℝ) := by
    have hT₀ : 0<T := by linarith
    have hz : 3≤Real.exp (4*T) := by linarith [Real.add_one_le_exp (4*T)]
    have HEX (q : ℕ) : T<x q ↔ Real.exp (4*T)<(q:ℝ) := by
      by_cases hq : q=0
      · subst q
        simp [x,not_lt_of_ge (Real.exp_pos (4*T)).le,not_lt_of_ge hT₀.le]
      · have hq₀ : (0:ℝ)<q := by exact_mod_cast (Nat.pos_of_ne_zero hq)
        change T < Real.log (q:ℝ)/4 ↔ _
        rw [lt_div_iff₀ (by norm_num : (0:ℝ)<4),←Real.exp_lt_exp,Real.exp_log hq₀,mul_comm T]
    have H₀ := (HK (Real.exp (4*T)) hz).2
    rw [Real.log_exp] at H₀
    simpa only [f,HEX,show (-(3/2:ℝ)+1/8)=-(11/8:ℝ) by norm_num,
      Real.mul_rpow (by norm_num : 0≤(4:ℝ)) hT₀.le,mul_assoc] using H₀
  have HS := pratt_label_weighted_summable_of_tail f x (5/4) (11/8) (K*(4:ℝ)^(-(11/8):ℝ))
     (fun q=>abs_nonneg _) hf hX (by norm_num) (by norm_num) (by positivity) hTail
  refine (HS.mul_right ((4:ℝ)^(5/4:ℝ))).congr (fun q=>?_)
  rw [mul_assoc,←Real.mul_rpow (hX q) (by norm_num)]
  have H : x q*4=Real.log (q:ℝ) := by unfold x; ring
  rw [H]

#print axioms pratt_labels_log_weighted_discrepancy
end
end Pratt
