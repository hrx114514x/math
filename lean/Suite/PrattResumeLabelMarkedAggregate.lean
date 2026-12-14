import Suite.PrattResumeLabelPatternsSubpower
import Suite.PrattResumeLabelMarkedEventual

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Arbitrary-power aggregate Hughes transfer across every actual fixed-size
band pattern. Does not assert bounds for unmarked cofactor values or a
Cramér model main term. -/
theorem pratt_label_marked_aggregate_from_H (H : PrattLabelsExternalH)
    (C θ κ A : ℝ) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,1≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ S : Finset ℕ, (∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W : ℕ→ℝ, ∀ ρ : Finset ℕ → ℕ → ℝ,
      (∀ d,|W d|≤U^3) → (∀ T v,|ρ T v|≤1) →
      |∑ T∈S.powersetCard k,∑ h∈Finset.Icc 1 (2*X),
        prattMarkedCoefficient W (ρ T) h*prattLabelCofactorRow C κ X T (U^B) h|≤
        K*(X:ℝ)*U^(-A) := by
  obtain ⟨k,hk,B,K,hB,hK,HH⟩ := pratt_label_marked_eventual_from_H H C θ κ (A+1)
    hC hθ hθ' hκ hκ' (by linarith)
  have hθκ : κ≤θ := (hκ'.trans_le (min_le_left _ _)).le
  have hP := pratt_label_band_patterns_subpower C θ κ 1 k hC hθκ (by norm_num)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨k,hk,B,K,hB,hK,?_⟩
  filter_upwards [HH,hLog.eventually hP,hLog.eventually (eventually_ge_atTop (2:ℝ))] with X HX HP hU
  dsimp only
  change 2≤Real.log (X:ℝ) at hU
  intro S hS W ρ hW hρ
  let U := Real.log (X:ℝ)
  have hUp : 0<U := by change 0<Real.log (X:ℝ); linarith
  have HN := HP S hS
  rw [Real.rpow_one] at HN
  calc
    _ ≤ ∑ T∈S.powersetCard k,|∑ h∈Finset.Icc 1 (2*X),
        prattMarkedCoefficient W (ρ T) h*prattLabelCofactorRow C κ X T (U^B) h| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T∈S.powersetCard k,K*(X:ℝ)*U^(-(A+1)) := by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨hTS,hTk⟩ := Finset.mem_powersetCard.mp hT
      exact HX T hTk (fun i hi=>hS i (hTS hi)) W (ρ T) hW (hρ T)
    _ = (((S.powersetCard k).card):ℝ)*(K*(X:ℝ)*U^(-(A+1))) := by simp
    _ ≤ U*(K*(X:ℝ)*U^(-(A+1))) := mul_le_mul_of_nonneg_right HN (by positivity)
    _ = _ := by
      change U*(K*(X:ℝ)*U^(-(A+1)))=K*(X:ℝ)*U^(-A)
      calc
        _ = (K*(X:ℝ))*(U^(1:ℝ)*U^(-(A+1))) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [←Real.rpow_add hUp]; congr 2; ring

#print axioms pratt_label_marked_aggregate_from_H
end
end Pratt
