import Suite.PrattResumeLabelMarkedRepeatDeviation
import Suite.PrattResumeLabelSelectedDyadicTransfer

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

/-- Actual marking, not a surrogate coefficient: under H the true indicator
of at least k occupied bands has the selected discrepancy bound plus the
explicit genuine square-repetition row. -/
theorem pratt_label_dyadic_marked_transfer_with_repetitions (H : PrattLabelsExternalH)
    (C θ κ A : ℝ) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,1≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ S : Finset ℕ, (∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) →
      let I := Finset.Icc 1 (2*X)
      let F : ℕ→ℕ→ℝ := fun d m=>W d*prattLabelDyadicDifference X (U^B) (d*m+1)
      |∑ d∈I,∑ m∈I,F d m*prattLabelMarkedIndicator C κ U S k m|≤
        K*(X:ℝ)*U^(-A)+
        ∑ d∈I,∑ m∈I.filter (prattLabelHasBandRepeat C κ U S),|F d m| := by
  obtain ⟨k,hk,B,K,hB,hK,HH⟩ := pratt_label_dyadic_selected_transfer_from_H H C θ κ A
    hC hθ hθ' hκ hκ' hA
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨k,hk,B,K,hB,hK,?_⟩
  filter_upwards [HH,hLog.eventually (eventually_gt_atTop (0:ℝ))] with X HX hU
  dsimp only
  intro S hS W hW
  let U := Real.log (X:ℝ)
  let I := Finset.Icc 1 (2*X)
  let F : ℕ→ℕ→ℝ := fun d m=>W d*prattLabelDyadicDifference X (U^B) (d*m+1)
  let ρ := prattLabelPatternWeight C κ U S
  let G := ∑ d∈I,∑ m∈I,F d m*prattLabelSelectedMass C κ U S k m
  let J := ∑ d∈I,∑ m∈I,F d m*prattLabelMarkedIndicator C κ U S k m
  have H1 : |G|≤K*(X:ℝ)*U^(-A) := by
    unfold G prattLabelSelectedMass
    simp only [Finset.mul_sum]
    rw [show
      (∑ d∈I,∑ m∈I,∑ T∈S.powersetCard k,
        ∑ a∈(prattLabelBandProducts C κ U T).filter (fun a=>a∣m),
          F d m*ρ T (m/a))=
      (∑ T∈S.powersetCard k,∑ d∈I,∑ m∈I,
        ∑ a∈(prattLabelBandProducts C κ U T).filter (fun a=>a∣m),
          F d m*ρ T (m/a)) by
          calc
            _ = ∑ d∈I,∑ T∈S.powersetCard k,∑ m∈I,
              ∑ a∈(prattLabelBandProducts C κ U T).filter (fun a=>a∣m),
                F d m*ρ T (m/a) := Finset.sum_congr rfl (fun d _=>Finset.sum_comm)
            _ = _ := Finset.sum_comm]
    refine (le_of_eq (congrArg abs ?_)).trans
      (HX S hS W ρ hW (pratt_label_pattern_weight_unit C κ U S))
    apply Finset.sum_congr rfl
    intro T hT
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro m hm
    exact Finset.sum_congr rfl (fun a _=>by unfold F; ring)
  have H2 : |G-J|≤∑ d∈I,∑ m∈I.filter (prattLabelHasBandRepeat C κ U S),|F d m| :=
    pratt_label_marked_repeat_deviation C κ U hC hU S I (fun _=>I) k F
  change |J|≤_
  have ht : |J|≤|G|+|G-J| := by
    calc
      |J| = |G+(J-G)| := congrArg abs (by ring)
      _ ≤ |G|+|J-G| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm J G]
  exact ht.trans (add_le_add H1 H2)

#print axioms pratt_label_dyadic_marked_transfer_with_repetitions
end
end Pratt
