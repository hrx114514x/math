import Suite.PrattResumeHeightEndgameSets
import Suite.PrattResumeHeightSourceRounding

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1850000

def prattPowerGoodTop (Y M : ℕ) (G : ℕ→Prop) : Finset ℕ := by
  classical
  exact ((cutoffPowerBadParentPrimes Y M).filter G).biUnion
    (fun q=>prattFiniteGoodPrimeEndpoints M q G)

theorem pratt_large_prime_tilt_le_reciprocal (σ q : ℕ) (hq : 4≤q) :
    prattLogWeight σ q≤1/(q:ℝ) := by
  have H := Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤q by exact_mod_cast hq)
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at H
  have hL : 1≤Real.log (q:ℝ) := by linarith [Real.log_two_gt_d9]
  have hqP : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hp := mul_le_mul_of_nonneg_left (one_le_pow₀ hL : (1:ℝ)≤(Real.log (q:ℝ))^σ) hqP.le
  unfold prattLogWeight
  exact div_le_div_of_nonneg_left (by norm_num) hqP (by simpa only [mul_one] using hp)

theorem pratt_power_good_top_weight (σ Y M : ℕ) (G : ℕ→Prop)
    (t : ℝ) (ht : 1≤t) (hY : 4≤Y) (hM : 0<M)
    (hG : ∀ q,G q → q.Prime ∧ q≤M)
    (hRow : ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w) →
      ∑ w∈W,prattTiltedWord σ t q w≤2*Real.sqrt (Real.log (q:ℝ))) :
    ∑ p∈prattPowerGoodTop Y M G,prattLogWeight σ p≤
      (2*(Real.log (M:ℝ))^(1/2:ℝ)*(1+Real.log (M:ℝ)))*
      (1/((Y:ℝ)-1)+1/(Y:ℝ)) := by
  classical
  let R := (cutoffPowerBadParentPrimes Y M).filter G
  let W := prattLogWeight σ
  let L := Real.log (M:ℝ)
  have hB : 0≤2*L^(1/2:ℝ) := by positivity
  have hRoot (q : ℕ) (hq : q∈R) : 4≤q := by
    have hparent := (Finset.mem_filter.mp hq).1
    exact hY.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hparent).1).1
  have hrow (q : ℕ) (hq : q∈R) :
      ∑ p∈prattFiniteGoodPrimeEndpoints M q G,W p≤2*L^(1/2:ℝ)*(1/(q:ℝ)) := by
    have hg := (Finset.mem_filter.mp hq).2
    exact (pratt_finite_good_endpoints_mass σ M q G t ht
      (hG _ hg).1.one_lt (hG _ hg).2 (hRow _ hg)).trans
      (mul_le_mul_of_nonneg_left (pratt_large_prime_tilt_le_reciprocal σ q (hRoot q hq)) hB)
  have hPar := cutoffPowerBadParentPrimes_mass Y M (by omega) hM
  calc
    _ ≤ ∑ q∈R,∑ p∈prattFiniteGoodPrimeEndpoints M q G,W p :=
      pratt_biUnion_nonneg_sum _ _ W (pratt_log_tilted_mass_nonneg σ)
    _ ≤ ∑ q∈R,2*L^(1/2:ℝ)*(1/(q:ℝ)) := Finset.sum_le_sum hrow
    _ = (2*L^(1/2:ℝ))*(∑ q∈R,1/(q:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (2*L^(1/2:ℝ))*(∑ q∈cutoffPowerBadParentPrimes Y M,1/(q:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)) hB
    _ ≤ (2*L^(1/2:ℝ))*((1+L)*(1/((Y:ℝ)-1)+1/(Y:ℝ))) :=
        mul_le_mul_of_nonneg_left hPar hB
    _ = _ := by ring

#print axioms pratt_power_good_top_weight
end
end Pratt
