import Suite.PrattResumeLabelProperPowersRate
import Suite.PrattResumeLabelCramerBound

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2350000

theorem pratt_label_proper_power_weighted_error (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) →
      ∀ S : Finset ℕ, S⊆prattLabelProperPowersShift (2*X) →
      |∑ h∈S,(∑ d∈h.divisors,W d)*prattLabelVonMangoldt (h+1)|≤K*(X:ℝ)*U^(-A) := by
  obtain ⟨K,hK,HH⟩ := pratt_label_proper_power_dyadic_divisors (A+4) (by linarith)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [HH,hLog.eventually (eventually_ge_atTop (2:ℝ)),eventually_ge_atTop (1:ℕ)]
    with X HX hU hX
  dsimp only
  intro W hW S hS
  let U := Real.log (X:ℝ)
  have hU₁ : 2≤U := hU
  have hU₀ : 0<U := by linarith
  have hXp : 0<(X:ℝ) := by exact_mod_cast hX
  have hL₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hLog2X : Real.log ((2*X:ℕ):ℝ)≤2*U := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXp.ne']
    change Real.log 2+U≤2*U
    linarith only [hL₂,hU₁]
  have H (h : ℕ) (hh : h∈S) :
      |(∑ d∈h.divisors,W d)*prattLabelVonMangoldt (h+1)|≤(2*U^4)*(h.divisors.card:ℝ) := by
    have HP := pratt_label_von_mangoldt_bound (h+1)
      (Nat.succ_lt_succ (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS hh)).1).1)
    have hN : h+1≤2*X := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hS hh)).2).1).2
    have Hpl : prattLabelVonMangoldt (h+1)≤2*U := HP.2.trans
      ((Real.log_le_log (by positivity) (show ((h+1:ℕ):ℝ)≤((2*X:ℕ):ℝ) by exact_mod_cast hN)).trans hLog2X)
    have hD : |∑ d∈h.divisors,W d|≤(h.divisors.card:ℝ)*U^3 :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun _=>U^3) (fun d _=>hW d)).trans_eq (by simp))
    rw [abs_mul,abs_of_nonneg HP.1]
    exact (mul_le_mul hD Hpl HP.1 (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ h∈S,|(∑ d∈h.divisors,W d)*prattLabelVonMangoldt (h+1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h∈S,(2*U^4)*(h.divisors.card:ℝ) := Finset.sum_le_sum H
    _ = (2*U^4)*(∑ h∈S,(h.divisors.card:ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2*U^4)*(K*(X:ℝ)*U^(-(A+4))) := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>by positivity)).trans HX) (by positivity)
    _ = (2*K)*(X:ℝ)*(U^4*U^(-(A+4))) := by ring
    _ = _ := by
      rw [←Real.rpow_natCast U 4,←Real.rpow_add hU₀]
      norm_num only [Nat.cast_ofNat]
      rw [show (4:ℝ) + -(A+4) = -A by ring]

#print axioms pratt_label_proper_power_weighted_error
end
end Pratt
