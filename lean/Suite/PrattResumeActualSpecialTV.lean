import Suite.PrattResumeSpecialFirstSum
import Suite.PrattResumeSpecialLocalFixed

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1700000

def prattSpecialTVConstant (K : ℝ) : ℝ :=
  (prattExplicitPathRateConstant prattPathSieveConstant K+
    1+4*prattPathSieveConstant+32*prattPathSieveConstant*Real.exp 1*K)*
      (2/(1-prattDescentBase))

/-- Actual local-test first-long/small-tail bound: an entire range of
    admissible first indices extending to F times the small-prime log
    cutoff costs a single multiplicative F, uniformly over 0≤τ≤2. -/
theorem pratt_special_local_TV (I S : Finset ℕ) (Y N n q : ℕ) (F K τ : ℝ)
    (hF : 0≤F) (hK : 1≤K) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (hCap : prattScale N≤K*Real.log (Y:ℝ))
    (hI : ∀ i∈I,12 ≤ i ∧ Real.log (Y:ℝ)≤prattScale i ∧ prattScale i≤F*Real.log (Y:ℝ))
    (hS : ∀ i∈S,i ≤ N)
    (hq : q.Coprime (prattCutoffModulus Y)) :
    let A := I.biUnion prattMultiplierIndex
    let B (j : ℕ) := if j ≤ N then prattMultiplierIndex j else ∅
    let G (a : ℕ) := a.Coprime (prattCutoffModulus Y)
    prattIndexSum S n (fun is=>prattSpecialFirstMass A B G (fun m=>τ/(m:ℝ)) is q) ≤
      F*(prattSpecialTVConstant K)^(n+1) := by
  classical
  let A := I.biUnion prattMultiplierIndex
  let B (j : ℕ) := if j ≤ N then prattMultiplierIndex j else ∅
  let G (a : ℕ) := a.Coprime (prattCutoffModulus Y)
  let C₀ := prattExplicitPathRateConstant prattPathSieveConstant K
  let D := prattPathSieveConstant
  let C := C₀+1+4*D+32*D*Real.exp 1*K
  let L := Real.log (Y:ℝ)
  have hLp : 0<L := (mul_pos (by norm_num) (Real.log_pos (by norm_num))).trans_le hY
  have hD : 0≤D := by unfold D prattPathSieveConstant; positivity
  have hK0 : 0≤K := zero_le_one.trans hK
  obtain ⟨hC₀,hOne₀,hTwo₀⟩ := pratt_local_path_rates_explicit Y K τ hY hYp hK hτ hτ₂
  have hC : 0≤C := by unfold C; positivity
  have hC₀C : C₀≤C := by unfold C; nlinarith [show 0≤32*D*Real.exp 1*K by positivity]
  have hC₁ : 1≤C := by unfold C; nlinarith [show 0≤32*D*Real.exp 1*K by positivity]
  have hCB : 4*D≤C := by unfold C; nlinarith [show 0≤32*D*Real.exp 1*K by positivity]
  have hCB' : 32*D*Real.exp 1*K≤C^2 := by
    have H : 32*D*Real.exp 1*K≤C := by unfold C; linarith
    refine H.trans ?_
    nlinarith [sq_nonneg (C-1)]
  have hScale (j : ℕ) (hj : j ≤ N) : prattScale j≤K*L := by
    have H : prattScale j≤prattScale N := by
      unfold prattScale
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj)
        (Real.log_nonneg (by norm_num))
    exact H.trans hCap
  have hOne (i a : ℕ) (ha : G a) :
      (∑ m∈(B i).filter (fun m=>G (m*a+1)),τ/(m:ℝ))≤C := by
    by_cases hi : i ≤ N
    · unfold B
      rw [if_pos hi]
      have H := hOne₀ i a ha
      dsimp only at H
      rw [if_pos (hScale i hi)] at H
      exact H.trans hC₀C
    · unfold B
      simp [hi,hC]
  have hTwo (i j a : ℕ) (ha : G a) :
      (∑ m∈(B i).filter (fun m=>G (m*a+1)),
        (τ/(m:ℝ))*(∑ h∈(B j).filter (fun h=>G (h*(m*a+1)+1)),τ/(h:ℝ)))≤
        C^2*((1:ℝ)/2)^(i-j) := by
    by_cases hi : i ≤ N
    · by_cases hj : j ≤ N
      · have H := hTwo₀ i j a ha
        dsimp only at H
        rw [if_pos (hScale i hi),if_pos (hScale j hj)] at H
        unfold B
        rw [if_pos hi,if_pos hj]
        exact H.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₀.le hC₀C _)
          (by positivity))
      · unfold B
        simp only [hj,if_false,Finset.filter_empty,Finset.sum_empty,mul_zero,Finset.sum_const_zero]
        positivity
    · unfold B
      simp only [hi,if_false,Finset.filter_empty,Finset.sum_empty]
      positivity
  have hfilt (a h : ℕ) :
      A.filter (fun m=>G (m*a+1) ∧ (h=0 ∨ G (h*(m*a+1)+1))) =
        A.filter (prattTwoStepLocalTest (prattCutoffModulus Y) a h) := by
    ext m
    simp only [Finset.mem_filter,G,prattTwoStepLocalTest,Nat.mul_comm a m]
  have hFirst (a : ℕ) (ha : G a) :
      (∑ m ∈ A.filter (fun m=>G (m*a+1)),τ/(m:ℝ))≤F*C := by
    have H := pratt_special_local_fixed I Y a 0 F hF hY hYp ha hI
    dsimp only at H
    rw [←hfilt] at H
    simp only [true_or,and_true,if_true,mul_one] at H
    have Hsum :
        (∑ m∈A.filter (fun m=>G (m*a+1)),τ/(m:ℝ)) =
          τ*∑ m∈A.filter (fun m=>G (m*a+1)),1/(m:ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _=>by ring)
    rw [Hsum]
    calc
      _ ≤ τ*(2*F*D) := mul_le_mul_of_nonneg_left H hτ
      _ ≤ 2*(2*F*D) := mul_le_mul_of_nonneg_right hτ₂ (by positivity)
      _ = F*(4*D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCB hF
  have hFirstPair (j a : ℕ) (ha : G a) :
      (∑ m∈A.filter (fun m=>G (m*a+1)),
        (τ/(m:ℝ))*(∑ h∈(B j).filter (fun h=>G (h*(m*a+1)+1)),τ/(h:ℝ))) ≤
        F*C^2*((1:ℝ)/2)^(N-j) := by
    by_cases hj : j ≤ N
    · unfold B
      rw [if_pos hj,←prattScale_ratio N j hj]
      have hFix (h : ℕ) (hh : h∈prattMultiplierIndex j) :
          (∑ m∈A.filter (fun m=>G (m*a+1) ∧ G (h*(m*a+1)+1)),1/(m:ℝ)) ≤
            (2*F*D/L)*((h:ℝ)/(h.totient:ℝ)) := by
        have hp := (prattMultiplierIndex_log_range j h hh).1
        have H := pratt_special_local_fixed I Y a h F hF hY hYp ha hI
        dsimp only at H
        rw [←hfilt] at H
        simp only [hp.ne',false_or,if_false] at H
        exact H.trans_eq (by ring)
      have H := pratt_pair_harmonic_from_fixed_second A (prattMultiplierIndex j) G a
        τ (prattScale j) (2*F*D/L) hτ (prattScale_half_le j) (by positivity)
        (fun h hh=>⟨(prattMultiplierIndex_log_range j h hh).1,
          (prattMultiplierIndex_log_range j h hh).2.2⟩) hFix
      have HT : τ^2≤4 := by nlinarith
      have Hratio :
          prattScale j/L≤K*(prattScale j/prattScale N) := by
        apply (div_le_iff₀ hLp).mpr
        have Hcap := mul_le_mul_of_nonneg_right hCap
          (show 0≤prattScale j/prattScale N from div_nonneg (prattScale_pos _).le (prattScale_pos _).le)
        have HE : prattScale N*(prattScale j/prattScale N)=prattScale j := by
          field_simp [(prattScale_pos N).ne']
        rw [HE] at Hcap
        exact Hcap.trans_eq (by ring)
      calc
        _ ≤ _ := H
        _ ≤ 4*(2*F*D/L*(4*Real.exp 1*prattScale j)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right HT
            (mul_nonneg (by positivity) (mul_nonneg (by positivity) (prattScale_pos _).le))
        _ = (32*F*D*Real.exp 1)*(prattScale j/L) := by ring
        _ ≤ (32*F*D*Real.exp 1)*(K*(prattScale j/prattScale N)) :=
          mul_le_mul_of_nonneg_left Hratio (by positivity)
        _ = (F*(32*D*Real.exp 1*K))*(prattScale j/prattScale N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCB' hF)
          (div_nonneg (prattScale_pos _).le (prattScale_pos _).le)
    · unfold B
      simp only [hj,if_false,Finset.filter_empty,Finset.sum_empty,mul_zero,Finset.sum_const_zero]
      positivity
  exact pratt_special_first_sum A B G (fun m=>τ/(m:ℝ)) (fun _=>by positivity)
    C F hC hF N hOne hTwo hFirst hFirstPair S hS n q hq

#print axioms pratt_special_local_TV
end
end Pratt
