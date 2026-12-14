import Suite.PrattResumeLabelRenewalMass
import Suite.PrattResumeLabelCenteredCancel
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_label_log_interval_any :
    ∃ K : ℝ,0<K ∧ ∀ (S : Finset ℕ) (a b : ℝ), a≤b →
      (∀ q∈S,q.Prime ∧ a<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤b) →
      (∑ q∈S,Real.log (q:ℝ)/((q:ℝ)-1))≤K*(1+b-a) := by
  let M := prattLabelMertensError
  have hM : 0≤M := pratt_label_mertens_error_nonneg
  refine ⟨4*(1+M),by positivity,?_⟩
  intro S a b hab hS
  have hPre : (∑ q∈S,prattLabelPrimeLogWeight q)≤2*(1+M)*(1+b-a) := by
    by_cases ha : 1≤a
    · have H := pratt_label_prime_log_interval S a b ha hab hS
      change (∑ q∈S,prattLabelPrimeLogWeight q)≤b-a+2*M at H
      nlinarith only [H,mul_nonneg hM (show 0≤b-a by linarith),hab]
    · let v := max 1 b
      have hv : 1≤v := le_max_left _ _
      have hB : b≤v := le_max_right _ _
      have hV : v≤1+b-a := by
        apply max_le
        · linarith
        · linarith [lt_of_not_ge ha]
      have hSub : S⊆prattLabelExpPrimeCut v := by
        intro q hq
        obtain ⟨hp,_,hl⟩:=hS q hq
        have hq₀ : 0<(q:ℝ) := by exact_mod_cast hp.pos
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,Nat.le_floor
          ((Real.exp_log hq₀).symm.trans_le (Real.exp_le_exp.mpr (hl.trans hB)))⟩,hp⟩
      have hMer := (le_abs_self _).trans (pratt_label_mertens_real_profile v hv)
      change (∑ q∈prattLabelExpPrimeCut v,prattLabelPrimeLogWeight q)-v≤M at hMer
      have H := Finset.sum_le_sum_of_subset_of_nonneg hSub
        (fun q hq _=>pratt_label_prime_log_weight_nonneg q (Finset.mem_filter.mp hq).2)
      nlinarith only [H,hMer,hV,hM,mul_nonneg hM (show 0≤b-a by linarith),hab]
  calc
    _ ≤ ∑ q∈S,2*prattLabelPrimeLogWeight q := by
      apply Finset.sum_le_sum
      intro q hq
      have hqP := (hS q hq).1
      have hq₂ : 2≤(q:ℝ) := by exact_mod_cast hqP.two_le
      have hq₀ : 0<(q:ℝ) := by linarith
      have hL := Real.log_nonneg (show (1:ℝ)≤q by linarith)
      unfold prattLabelPrimeLogWeight
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ (by linarith : (0:ℝ)<(q:ℝ)-1) hq₀).mpr
      nlinarith only [mul_nonneg hL (show 0≤(q:ℝ)-2 by linarith)]
    _ = 2*(∑ q∈S,prattLabelPrimeLogWeight q) := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hPre (by norm_num)).trans_eq (by ring)

#print axioms pratt_label_log_interval_any
end
end Pratt
