import Suite.PrattResumeLabelMarkedWeightedDifference

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Under the quoted cofactor H premise, the marked weighted
    prime-minus-Cramér term itself has any prescribed logarithmic
    saving, uniformly over the actual band choices and bounded weights.
    This theorem does not assert the unmarked or model main term. -/
theorem pratt_label_marked_eventual_from_H (H : PrattLabelsExternalH)
    (C θ κ A : ℝ) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,1≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ T : Finset ℕ, T.card=k →
      (∀ i∈T,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W ρ : ℕ→ℝ, (∀ d,|W d|≤U^3) → (∀ v,|ρ v|≤1) →
      |∑ h∈Finset.Icc 1 (2*X),prattMarkedCoefficient W ρ h*prattLabelCofactorRow C κ X T (U^B) h|≤
        K*(X:ℝ)*U^(-A) := by
  let E := 2*A+16
  let R := A+12
  obtain ⟨k,hk,B,K,hB,hK,HH⟩:=H C θ κ E 1 hC hθ hθ' hκ hκ' (by unfold E; linarith)
  let K' := 2*3^7*(2+Real.exp 8*(1+B))
  have hK' : 0<K' := by unfold K'; have HB := zero_le_one.trans hB; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨k,hk,B,K+K',hB,add_pos hK hK',?_⟩
  filter_upwards [HH,hLog.eventually (eventually_ge_atTop (2:ℝ))] with X HX hU
  dsimp only
  change 2≤Real.log (X:ℝ) at hU
  intro T hT hT' W ρ hW hρ
  let U := Real.log (X:ℝ)
  have H1 := pratt_label_marked_weighted_difference C κ X T B R E K hB hU W ρ hW hρ
    (HX T hT hT')
  have H2 : U^(-A-1:ℝ)≤U^(-A) := Real.rpow_le_rpow_of_exponent_le
    (by linarith only [hU] : 1≤U) (by linarith)
  have Ha : 3+R-E=-A-1 := by unfold R E; ring
  have Hb : 11-R=-A-1 := by unfold R; ring
  rw [Ha,Hb] at H1
  exact H1.trans ((add_le_add (mul_le_mul_of_nonneg_left H2 (by positivity : 0≤K*(X:ℝ)))
    (mul_le_mul_of_nonneg_left H2 (by positivity : 0≤K'*(X:ℝ)))).trans_eq (by ring))

#print axioms pratt_label_marked_eventual_from_H
end
end Pratt
