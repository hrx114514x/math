import Suite.PrattResumeLabelCardWeightedUnmarked
import Suite.PrattResumeLabelCardExpectationBudget
import Suite.PrattResumeLabelWeightedUnmarked
import Suite.PrattResumeLabelMarkedLargeSieve
import Suite.PrattResumeLabelExpectationBudget
import Suite.PrattResumeLabelChooseBandParameters
import Suite.PrattResumeLabelMangoldtPrimeLog

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3100000

/-- The full source weighted comparison at logarithmically weighted primes;
all sieve, repeat and Cramér-model pieces are genuine. Hughes H is the
only external number-theoretic premise. -/
theorem pratt_label_marked_law_log_weighted_card (j : ℕ) (H : PrattLabelsExternalH) (a A : ℝ)
    (ha : 0<a) (ha' : a<1/2) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
    ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) → (∀ d∉prattLabelValidDivisorsCard j X,W d=0) →
      |prattLabelDyadicPrimeLogSum X W-prattLabelDivisorExpectationCard j X W|≤
        K*((X:ℝ)*U^(-A)+(X:ℝ)*U^(1-a)*prattLabelDivisorBudgetCard j X W) := by
  obtain ⟨C,θ,κ,hC,hθ,hθ',hκ,hκ',hγ⟩:=pratt_label_choose_band_parameters a ha ha'
  have hκθ : κ<θ := hκ'.trans_le (min_le_left _ _)
  obtain ⟨k,hk,B,KM,hB,hKM,HM⟩:=pratt_label_dyadic_marked_discrepancy_from_H_large_sieve H
    C θ κ A (A+5) (by linarith) hC hθ hθ' hκ hκ' hA
  obtain ⟨KU,hKU,HU⟩:=pratt_label_weighted_unmarked_card j C θ κ a B k hC hκ hκθ hθ' ha (by linarith) hγ
  obtain ⟨KP,hKP,HP⟩:=pratt_label_dyadic_restricted_proper_error A hA
  obtain ⟨KC,hKC,HC⟩:=pratt_label_weighted_cramer_main_card j A B hA hB
  let K := KM+KU+KP+KC
  have hK : 0<K := by unfold K; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K,hK,?_⟩
  filter_upwards [HM,HU,HP,HC,hLog.eventually (pratt_label_legal_eventual C θ κ hC hκθ),
    hLog.eventually (eventually_gt_atTop (0:ℝ))] with X Hm Hu Hp Hc HL hU
  dsimp only
  intro W hW hWS
  let U := Real.log (X:ℝ)
  let S := prattLabelAllBands C θ κ U
  let X0 := (X:ℝ)*U^(-A)
  let X1 := (X:ℝ)*U^(1-a)*prattLabelDivisorBudgetCard j X W
  have hX0 : 0≤X0 := by unfold X0; positivity
  have hX1 : 0≤X1 := by
    exact mul_nonneg (by positivity) (pratt_label_divisor_budget_nonneg_card j X W hU)
  let M := prattLabelMarkedAffineDifference X C θ κ B k W
  let P := prattLabelMarkedProperError X C θ κ k W
  let Q := prattLabelUnmarkedAffineDifference X C θ κ B k W
  let Z := prattLabelDyadicAffineSum X W (prattLabelCramer (U^B))
  let E := prattLabelDivisorExpectationCard j X W
  let L := prattLabelDyadicPrimeLogSum X W
  have HT (i : ℕ) (hi : i∈S) : C*prattLabelBandStart C κ U i≤U^θ :=
    (pratt_label_all_bands_exact C θ κ U i hC hU HL).mp hi
  have hM : |M|≤KM*X0 := by
    have H := Hm S HT W hW
    change |M|≤KM*(X:ℝ)*U^(-A) at H
    exact H.trans_eq (by unfold X0; ring)
  have hP : |P|≤KP*X0 := by
    have H := Hp W hW (fun _ m=>k≤(prattLabelOccupied C κ U S m).card)
    have EQ : P = (∑ d∈Finset.Icc 1 (2*X),∑ m∈prattLabelCofactorDyad X d,
        @ite ℝ (k≤(prattLabelOccupied C κ U S m).card) (Classical.propDecidable _)
          (W d*prattLabelProperMangoldt (d*m+1)) 0) := by
      unfold P prattLabelMarkedProperError
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun m _ => ?_))
      split_ifs <;> rfl
    have HP' : |P|≤KP*(X:ℝ)*U^(-A) := by
      rw [EQ]
      exact H
    exact HP'.trans_eq (by unfold X0; ring)
  have hQ : |Q|≤KU*X1 := by
    have H := Hu W hWS
    change |Q|≤KU*(X:ℝ)*U^(1-a)*prattLabelDivisorBudgetCard j X W at H
    exact H.trans_eq (by unfold X1; ring)
  have hZ : |Z-E|≤KC*X0 := by
    have H := Hc W hW hWS
    change |Z-E|≤KC*(X:ℝ)*U^(-A) at H
    exact H.trans_eq (by unfold X0; ring)
  have HS := pratt_label_dyadic_mark_split X C θ κ B k W
  rw [pratt_label_prime_mangoldt_affine] at HS
  change L-Z=M-P+Q at HS
  change |L-E|≤K*(X0+X1)
  have HX : L-E=(M-P+Q)+(Z-E) := by linarith only [HS]
  rw [HX]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hM hP)) hQ)) hZ).trans ?_)
  calc
    _ = (KM+KP+KC)*X0+KU*X1 := by ring
    _ ≤ K*X0+K*X1 := add_le_add (mul_le_mul_of_nonneg_right (by unfold K; linarith) hX0)
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) hX1)
    _ = _ := by ring

#print axioms pratt_label_marked_law_log_weighted_card
end
end Pratt
