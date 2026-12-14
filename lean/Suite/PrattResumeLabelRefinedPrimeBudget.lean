import Suite.PrattResumeLabelPrimeLogWindow
import Suite.PrattResumeAttachHarmonic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- The source's refined first-moment denominator, before any transfer:
each unit band in the distance to U has uniformly bounded prime mass. -/
theorem pratt_label_refined_prime_budget (S : Finset ℕ) (U : ℝ)
    (hU : 2≤U) (hS : ∀ q∈S,q.Prime ∧ 2≤U-Real.log (q:ℝ)) :
    (∑ q∈S,prattLabelPrimeLogWeight q/(U-Real.log (q:ℝ)))≤
      (3+2*prattLabelMertensError)*(1+Real.log U) := by
  let s (q : ℕ) := U-Real.log (q:ℝ)
  let h (q : ℕ) := ⌊s q⌋₊
  let N := ⌊U⌋₊
  let I := Finset.Icc 1 N
  let K := 3+2*prattLabelMertensError
  have hN : 0<N := by
    change 1≤N
    exact Nat.le_floor (by simpa only [Nat.cast_one] using (show (1:ℝ)≤U from by linarith))
  have hmap : ∀ q∈S,h q∈I := by
    intro q hq
    have hq₁ : 1≤s q := by have hh := (hS q hq).2; change 2≤s q at hh; linarith
    have hq₂ : s q≤U := by
      have H := Real.log_nonneg (show (1:ℝ)≤q from by exact_mod_cast (hS q hq).1.one_lt.le)
      unfold s
      linarith
    exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa only [Nat.cast_one] using hq₁),Nat.floor_mono hq₂⟩
  change (∑ q∈S,prattLabelPrimeLogWeight q/s q)≤K*(1+Real.log U)
  rw [←Finset.sum_fiberwise_of_maps_to hmap]
  have hf (n : ℕ) (hn : n∈I) :
      (∑ q∈S.filter (fun q=>h q=n),prattLabelPrimeLogWeight q/s q)≤K/(n:ℝ) := by
    have hn₀ : (0:ℝ)<n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    let F := S.filter (fun q=>h q=n)
    have H (q : ℕ) (hq : q∈F) : q.Prime ∧
        (U-(n:ℝ))-2<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤U-(n:ℝ) := by
      obtain ⟨hqS,hqn⟩ := Finset.mem_filter.mp hq
      have htwo := (hS q hqS).2
      change 2≤s q at htwo
      have hqL : (n:ℝ)≤s q := hqn ▸ Nat.floor_le (by linarith)
      have hqR : s q<(n:ℝ)+1 := hqn ▸ Nat.lt_floor_add_one (s q)
      exact ⟨(hS q hqS).1,by unfold s at hqR; linarith,by unfold s at hqL; linarith⟩
    calc
      _ ≤ ∑ q∈F,prattLabelPrimeLogWeight q/(n:ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqS,hqn⟩ := Finset.mem_filter.mp hq
        have htwo := (hS q hqS).2
        change 2≤s q at htwo
        have hL : (n:ℝ)≤s q := hqn ▸ Nat.floor_le (by linarith)
        exact div_le_div_of_nonneg_left (pratt_label_prime_log_weight_nonneg q (H q hq).1) hn₀ hL
      _ = (∑ q∈F,prattLabelPrimeLogWeight q)/(n:ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (pratt_label_prime_log_window F _ H) hn₀.le
  have hK : 0≤K := by unfold K; linarith [pratt_label_mertens_error_nonneg]
  have hlog : Real.log (N:ℝ)≤Real.log U :=
    Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le (by linarith))
  calc
    _ ≤ ∑ n∈I,K/(n:ℝ) := Finset.sum_le_sum hf
    _ = K*(∑ n∈I,1/(n:ℝ)) := by simp only [Finset.mul_sum,mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pratt_harmonic_multipliers_le_log I N 1 (by norm_num) (fun n h=>by
        have H := Finset.mem_Icc.mp h
        exact ⟨H.1,H.2⟩)).trans (by rw [one_mul]; linarith)) hK

#print axioms pratt_label_refined_prime_budget
end
end Pratt
