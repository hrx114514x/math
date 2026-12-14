import Suite.PrattResumeLabelCardMarkedLawLog
import Suite.PrattResumeLabelMarkedLawLog
import Suite.PrattResumeLabelMangoldtPrimeLog

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

/-- labels.tex Lemma 1 (marked divisors), with the original prime sum,
cutoff and error weights. This theorem is conditional on the exact
cofactor proposition H and does not assert the later label limits. -/
theorem pratt_label_marked_divisor_law_card (j : ℕ) (H : PrattLabelsExternalH) (a A : ℝ)
    (ha : 0<a) (ha' : a<1/2) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
    ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) → (∀ d∉prattLabelValidDivisorsCard j X,W d=0) →
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,∑ d∈(p-1).divisors,W d)-
        ((X:ℝ)/U)*(∑ d∈prattLabelValidDivisorsCard j X,W d/(d.totient:ℝ))|≤
        K*((X:ℝ)*U^(-A)+(X:ℝ)*U^(-a)*prattLabelDivisorBudgetCard j X W) := by
  obtain ⟨K,hK,HH⟩ := pratt_label_marked_law_log_weighted_card j H a A ha ha' hA
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨2*K+((2:ℝ)^j),by positivity,?_⟩
  filter_upwards [HH,hLog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (2:ℕ)]
    with X HX hU hX
  dsimp only
  intro W hW hWS
  let U := Real.log (X:ℝ)
  let B := prattLabelDivisorBudgetCard j X W
  let T := (X:ℝ)*U^(-A)
  let Y := (X:ℝ)*U^(-a)*B
  let Z := (X:ℝ)*U^(1-a)*B
  let V (d : ℕ) := |W d|
  let M := prattLabelDivisorExpectationCard j X W
  let Mabs := prattLabelDivisorExpectationCard j X V
  let L := prattLabelDyadicPrimeLogSum X W
  let Labs := prattLabelDyadicPrimeLogSum X V
  let S := prattLabelDyadicPrimePlainSum X W
  have hU₁ : 1≤U := hU
  have hUp : 0<U := by linarith
  have hB : 0≤B := pratt_label_divisor_budget_nonneg_card j X W hUp
  have hT : 0≤T := by unfold T; positivity
  have hY : 0≤Y := by unfold Y; positivity
  have hZ : 0≤Z := by unfold Z; positivity
  have hv1 (d : ℕ) : |V d|≤U^3 := by simpa only [V,abs_abs] using hW d
  have hv2 (d : ℕ) (hd : d∉prattLabelValidDivisorsCard j X) : V d=0 := by unfold V; rw [hWS d hd,abs_zero]
  have H1 : |L-M|≤K*(T+Z) := HX W hW hWS
  have H2 : |Labs-Mabs|≤K*(T+Z) := by
    have H := HX V hv1 hv2
    unfold V at H
    rw [pratt_label_divisor_budget_abs_card] at H
    exact H
  have HE : Labs≤Mabs+K*(T+Z) := by have H := (abs_le.mp H2).2; linarith only [H]
  have HM : Mabs≤((2:ℝ)^j)*(X:ℝ)*U*B := pratt_label_expectation_abs_budget_card j X W hUp
  have HZY : Z/U=Y := by
    unfold Z Y
    have Hpow : U^(1-a)/U=U^(-a) := by
      nth_rw 2 [←Real.rpow_one U]
      rw [←Real.rpow_sub hUp,show (1:ℝ)-a-1=-a by ring]
    rw [show (X:ℝ)*U^(1-a)*B/U=(X:ℝ)*(U^(1-a)/U)*B by ring,Hpow]
  have HTZ : (T+Z)/U≤T+Y := by
    rw [add_div,HZY]
    exact add_le_add_right (div_le_self hT hU₁) _
  have HTZ₂ : (T+Z)/U^2≤T+Y := by
    rw [pow_two,←div_div]
    exact (div_le_self (div_nonneg (add_nonneg hT hZ) hUp.le) hU₁).trans HTZ
  have hUadj : (((2:ℝ)^j)*(X:ℝ)*U*B)/U^2≤((2:ℝ)^j)*Y := by
    have H : 1/U≤U^(-a) := by
      rw [Real.rpow_neg hUp.le,←one_div]
      have HS : U^a≤U := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hU₁ (by linarith : a≤1)
      exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hUp a) HS
    rw [show (((2:ℝ)^j)*(X:ℝ)*U*B)/U^2=((2:ℝ)^j)*(X:ℝ)*B*(1/U) by field_simp [hUp.ne']; ring]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by unfold Y; ring)
  have HN : |L/U-S|≤((2:ℝ)^j)*Y+K*(T+Y) := by
    have H := pratt_label_dyadic_prime_normalization X (by omega) W
    change |L/U-S|≤Labs/U^2 at H
    calc
      _ ≤ _ := H
      _ ≤ (Mabs+K*(T+Z))/U^2 := div_le_div_of_nonneg_right HE (sq_nonneg _)
      _ = Mabs/U^2+K*((T+Z)/U^2) := by ring
      _ ≤ _ := add_le_add ((div_le_div_of_nonneg_right HM (sq_nonneg _)).trans hUadj)
        (mul_le_mul_of_nonneg_left HTZ₂ hK.le)
  have HL : |L/U-M/U|≤K*(T+Y) := by
    rw [←sub_div,abs_div,abs_of_pos hUp]
    exact (div_le_div_of_nonneg_right H1 hUp.le).trans
      ((show (K*(T+Z))/U=K*((T+Z)/U) by ring).le.trans (mul_le_mul_of_nonneg_left HTZ hK.le))
  rw [←pratt_label_dyadic_prime_plain_original X (by omega) W]
  have hM : ((X:ℝ)/U)*(∑ d∈prattLabelValidDivisorsCard j X,W d/(d.totient:ℝ))=M/U := by
    unfold M prattLabelDivisorExpectationCard
    ring
  change |S-((X:ℝ)/U)*(∑ d∈prattLabelValidDivisorsCard j X,W d/(d.totient:ℝ))|≤(2*K+((2:ℝ)^j))*(T+Y)
  rw [hM,show S-M/U=(S-L/U)+(L/U-M/U) by ring]
  have HN' : |S-L/U|≤((2:ℝ)^j)*Y+K*(T+Y) := by rwa [abs_sub_comm]
  refine (abs_add_le _ _).trans ((add_le_add HN' HL).trans ?_)
  calc
    _ = (2*K)*(T+Y)+((2:ℝ)^j)*Y := by ring
    _ ≤ (2*K)*(T+Y)+((2:ℝ)^j)*(T+Y) := add_le_add_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hT) (by norm_num)) _
    _ = _ := by ring

#print axioms pratt_label_marked_divisor_law_card
end
end Pratt
