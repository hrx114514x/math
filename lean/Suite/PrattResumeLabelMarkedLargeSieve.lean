import Suite.PrattResumeLabelMarkedWeightedDifference
import Suite.PrattResumeLabelPatternsSubpower
import Suite.PrattResumeLabelMarkedActualReindex
import Suite.PrattResumeLabelMarkedRepeatDeviation
import Suite.PrattResumeLabelBandRepeatRate

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Under the quoted cofactor H premise, the marked weighted
    prime-minus-Cramér term itself has any prescribed logarithmic
    saving, uniformly over the actual band choices and bounded weights.
    This theorem does not assert the unmarked or model main term. -/
theorem pratt_label_marked_eventual_from_H_large_sieve (H : PrattLabelsExternalH)
    (C θ κ A B₀ : ℝ) (hB₀ : 1≤B₀) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,B₀≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ T : Finset ℕ, T.card=k →
      (∀ i∈T,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W ρ : ℕ→ℝ, (∀ d,|W d|≤U^3) → (∀ v,|ρ v|≤1) →
      |∑ h∈Finset.Icc 1 (2*X),prattMarkedCoefficient W ρ h*prattLabelCofactorRow C κ X T (U^B) h|≤
        K*(X:ℝ)*U^(-A) := by
  let E := 2*A+16
  let R := A+12
  obtain ⟨k,hk,B,K,hB,hK,HH⟩:=H C θ κ E B₀ hC hθ hθ' hκ hκ' (by unfold E; linarith)
  let K' := 2*3^7*(2+Real.exp 8*(1+B))
  have hK' : 0<K' := by unfold K'; have HB : 0≤B := zero_le_one.trans (hB₀.trans hB); positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨k,hk,B,K+K',hB,add_pos hK hK',?_⟩
  filter_upwards [HH,hLog.eventually (eventually_ge_atTop (2:ℝ))] with X HX hU
  dsimp only
  change 2≤Real.log (X:ℝ) at hU
  intro T hT hT' W ρ hW hρ
  let U := Real.log (X:ℝ)
  have H1 := pratt_label_marked_weighted_difference C κ X T B R E K (hB₀.trans hB) hU W ρ hW hρ
    (HX T hT hT')
  have H2 : U^(-A-1:ℝ)≤U^(-A) := Real.rpow_le_rpow_of_exponent_le
    (by linarith only [hU] : 1≤U) (by linarith)
  have Ha : 3+R-E=-A-1 := by unfold R E; ring
  have Hb : 11-R=-A-1 := by unfold R; ring
  rw [Ha,Hb] at H1
  exact H1.trans ((add_le_add (mul_le_mul_of_nonneg_left H2 (by positivity : 0≤K*(X:ℝ)))
    (mul_le_mul_of_nonneg_left H2 (by positivity : 0≤K'*(X:ℝ)))).trans_eq (by ring))

#print axioms pratt_label_marked_eventual_from_H_large_sieve
end
end Pratt


namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Arbitrary-power aggregate Hughes transfer across every actual fixed-size
band pattern. Does not assert bounds for unmarked cofactor values or a
Cramér model main term. -/
theorem pratt_label_marked_aggregate_from_H_large_sieve (H : PrattLabelsExternalH)
    (C θ κ A B₀ : ℝ) (hB₀ : 1≤B₀) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,B₀≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ S : Finset ℕ, (∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W : ℕ→ℝ, ∀ ρ : Finset ℕ → ℕ → ℝ,
      (∀ d,|W d|≤U^3) → (∀ T v,|ρ T v|≤1) →
      |∑ T∈S.powersetCard k,∑ h∈Finset.Icc 1 (2*X),
        prattMarkedCoefficient W (ρ T) h*prattLabelCofactorRow C κ X T (U^B) h|≤
        K*(X:ℝ)*U^(-A) := by
  obtain ⟨k,hk,B,K,hB,hK,HH⟩ := pratt_label_marked_eventual_from_H_large_sieve H C θ κ (A+1) B₀ hB₀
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

#print axioms pratt_label_marked_aggregate_from_H_large_sieve
end
end Pratt


namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Actual original (d,m,a)-side marked discrepancy, with arbitrary bounded
weights and an explicit Hughes hypothesis. -/
theorem pratt_label_dyadic_selected_transfer_from_H_large_sieve (H : PrattLabelsExternalH)
    (C θ κ A B₀ : ℝ) (hB₀ : 1≤B₀) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,B₀≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ S : Finset ℕ, (∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W : ℕ→ℝ, ∀ ρ : Finset ℕ → ℕ → ℝ,
      (∀ d,|W d|≤U^3) → (∀ T v,|ρ T v|≤1) →
      |∑ T∈S.powersetCard k,∑ d∈Finset.Icc 1 (2*X),∑ m∈Finset.Icc 1 (2*X),
        ∑ a∈(prattLabelBandProducts C κ U T).filter (fun a=>a∣m),
        W d*ρ T (m/a)*prattLabelDyadicDifference X (U^B) (d*m+1)|≤
        K*(X:ℝ)*U^(-A) := by
  obtain ⟨k,hk,B,K,hB,hK,HH⟩ := pratt_label_marked_aggregate_from_H_large_sieve H C θ κ A B₀ hB₀
    hC hθ hθ' hκ hκ' hA
  refine ⟨k,hk,B,K,hB,hK,?_⟩
  filter_upwards [HH] with X HX
  dsimp only
  intro S hS W ρ hW hρ
  simp_rw [pratt_label_marked_actual_reindex C κ X _ ((Real.log (X:ℝ))^B) W]
  exact HX S hS W ρ hW hρ

#print axioms pratt_label_dyadic_selected_transfer_from_H_large_sieve
end
end Pratt


namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

/-- Actual marking, not a surrogate coefficient: under H the true indicator
of at least k occupied bands has the selected discrepancy bound plus the
explicit genuine square-repetition row. -/
theorem pratt_label_dyadic_marked_transfer_with_repetitions_large_sieve (H : PrattLabelsExternalH)
    (C θ κ A B₀ : ℝ) (hB₀ : 1≤B₀) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,B₀≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ S : Finset ℕ, (∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) →
      let I := Finset.Icc 1 (2*X)
      let F : ℕ→ℕ→ℝ := fun d m=>W d*prattLabelDyadicDifference X (U^B) (d*m+1)
      |∑ d∈I,∑ m∈I,F d m*prattLabelMarkedIndicator C κ U S k m|≤
        K*(X:ℝ)*U^(-A)+
        ∑ d∈I,∑ m∈I.filter (prattLabelHasBandRepeat C κ U S),|F d m| := by
  obtain ⟨k,hk,B,K,hB,hK,HH⟩ := pratt_label_dyadic_selected_transfer_from_H_large_sieve H C θ κ A B₀ hB₀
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

#print axioms pratt_label_dyadic_marked_transfer_with_repetitions_large_sieve
end
end Pratt


namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- All marked cofactors on the actual source dyad, including those with
repeated band factors. The only hypothesis beyond the source parameter
constraints is the exact external H. This is not the unmarked comparison
or the Cramér model main term. -/
theorem pratt_label_dyadic_marked_discrepancy_from_H_large_sieve (H : PrattLabelsExternalH)
    (C θ κ A B₀ : ℝ) (hB₀ : 1≤B₀) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,B₀≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ S : Finset ℕ, (∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) →
      |∑ d∈Finset.Icc 1 (2*X),∑ m∈Finset.Icc 1 (2*X),
        (W d*prattLabelDyadicDifference X (U^B) (d*m+1))*
          prattLabelMarkedIndicator C κ U S k m|≤K*(X:ℝ)*U^(-A) := by
  obtain ⟨k,hk,B,K,hB,hK,HH⟩ :=
    pratt_label_dyadic_marked_transfer_with_repetitions_large_sieve H C θ κ A B₀ hB₀ hC hθ hθ' hκ hκ' hA
  let D := 8*(2+Real.exp 8*(1+B))
  have hD : 0<D := by
    have := zero_le_one.trans (hB₀.trans hB)
    unfold D
    positivity
  refine ⟨k,hk,B,K+D,hB,add_pos hK hD,?_⟩
  filter_upwards [HH,pratt_label_dyadic_band_repeat_rate C κ A B hC hκ hA (hB₀.trans hB)] with X HX HR
  dsimp only
  intro S hS W hW
  exact (HX S hS W hW).trans ((add_le_add_left (HR S W hW) _).trans_eq (by unfold D; ring))

#print axioms pratt_label_dyadic_marked_discrepancy_from_H_large_sieve
end
end Pratt
