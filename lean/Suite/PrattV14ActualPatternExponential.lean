import Suite.PrattV14MomentPatternBudget

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1400000

def prattPatternLossConstant (C : ℕ) : ℝ :=
  2*((8*((C:ℝ)+7)+3)+(14*((C:ℝ)+6))*(4518*(14*((C:ℝ)+6))+13))

/-- Fully instantiated elementary O(k U w²) bound for the actual
    factor-record pattern product, with an explicit absolute constant
    depending only on the chosen fixed sieve truncation parameter C. -/
theorem pratt_actual_pattern_exponential
    (C P K H L Z k : ℕ) (ℓ v : ℝ)
    (hℓ : 0<ℓ) (hU : 1≤Real.log ℓ) (hV : v≤2*ℓ)
    (hV0 : Real.log ℓ≤v) (hKj : (k:ℝ)*v≤v+250*ℓ)
    (hL : 2≤L) (hLℓ : (L:ℝ)≤ℓ)
    (hZ : 2≤Z) (hZlog : Real.log (Z:ℝ)≤ℓ)
    (hP : (P:ℝ)≤6*(1+Real.log (v/Real.log ℓ)))
    (hK : K=2*(C+P)*(P+1))
    (hH : H=⌈Real.exp (8*((C+P:ℕ)+1)*Real.log L)⌉₊) :
    ((H+1:ℕ):ℝ)^(2*k)*(((2*k)*K:ℕ):ℝ)^((2*k)*K)*
      (2+∑ p∈cutoffPrimes Z,1/(p:ℝ))^((2*k)*K) ≤
      Real.exp (prattPatternLossConstant C*(k:ℝ)*Real.log ℓ*
        (1+Real.log (v/Real.log ℓ))^2) := by
  let U := Real.log ℓ
  let w := 1+Real.log (v/U)
  let A₁ : ℝ := 8*((C:ℝ)+7)+3
  let A₂ : ℝ := 14*((C:ℝ)+6)
  let A₃ : ℝ := 4518*A₂+3
  have hU0 : 0<U := by dsimp [U]; linarith
  have hv1 : 1≤v := hU.trans hV0
  have hv0 : 0<v := by linarith
  have hw : 1≤w := by
    have H := Real.log_nonneg ((le_div_iff₀ hU0).mpr (by simpa using hV0))
    dsimp [w]
    linarith
  have hlog2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hwU : w≤3*U := by
    have H1 : v/U≤v := (div_le_iff₀ hU0).mpr (by nlinarith)
    have H2 := Real.log_le_log (div_pos hv0 hU0) (H1.trans hV)
    rw [Real.log_mul (by norm_num) hℓ.ne'] at H2
    change Real.log (v/U)≤Real.log 2+U at H2
    change 1+Real.log (v/U)≤3*U
    linarith
  have hK2 : (K:ℝ)≤A₂*w^2 := hK ▸ pratt_crossing_large_count_budget C P w hw hP
  have ht : (2*k:ℕ)≤502*ℓ := by
    have H : v+250*ℓ≤(1+250*ℓ)*v := by
      nlinarith [mul_le_mul_of_nonneg_left hv1 (show 0≤250*ℓ by positivity)]
    have hk' : (k:ℝ)≤1+250*ℓ := (mul_le_mul_right hv0).mp (hKj.trans H)
    have hℓ1 : 1≤ℓ := by
      have H := Real.log_le_sub_one_of_pos hℓ
      linarith
    push_cast
    linarith
  have hUL : U≤Real.exp U := by linarith [Real.add_one_le_exp U]
  have hTK : (((2*k)*K:ℕ):ℝ)≤Real.exp (A₃*U) := by
    have HU : w≤3*Real.exp U := hwU.trans (by linarith)
    have Hsq := pow_le_pow_left₀ (show 0≤w by linarith) HU 2
    have HK : (K:ℝ)≤A₂*(3*Real.exp U)^2 := hK2.trans (mul_le_mul_of_nonneg_left Hsq (by dsimp[A₂]; positivity))
    have H := mul_le_mul ht HK (show (0:ℝ)≤K by positivity) (by positivity : 0≤502*ℓ)
    have HE : 502*ℓ*(A₂*(3*Real.exp U)^2)=4518*A₂*Real.exp (3*U) := by
      rw [show ℓ=Real.exp U from (Real.exp_log hℓ).symm,
        show Real.exp (3*U)=(Real.exp U)^3 by rw [show 3*U=(3:ℕ)*U by norm_num,Real.exp_nat_mul]]
      ring
    rw [HE] at H
    change ((2*k*K:ℕ):ℝ)≤_
    apply (by exact_mod_cast H : ((2*k*K:ℕ):ℝ)≤4518*A₂*Real.exp (3*U)).trans
    have H₁ : 4518*A₂≤Real.exp (4518*A₂*U) := by
      have HA : 0≤4518*A₂ := by dsimp[A₂]; positivity
      linarith [Real.add_one_le_exp (4518*A₂*U),
        mul_le_mul_of_nonneg_left (show 1≤U from hU) HA]
    have HH := mul_le_mul_of_nonneg_right H₁ (Real.exp_pos (3*U)).le
    rw [← Real.exp_add] at HH
    apply HH.trans_eq
    unfold A₃
    congr 1
    ring
  have Hprime : 2+(∑ p∈cutoffPrimes Z,1/(p:ℝ))≤Real.exp (10*U) := by
    have H := prime_reciprocal_cutoff_loglog Z hZ
    simp_rw [one_div] at H
    have HlogZ : 0<Real.log (Z:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<Z))
    have Hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
    have HV : Real.log (Z:ℝ)/Real.log 2≤2*ℓ := by
      apply (div_le_iff₀ Hlog2).mpr
      have HH := mul_le_mul_of_nonneg_left pratt_log_two_lower (show 0≤2*ℓ by positivity)
      linarith
    have HL := Real.log_le_log (div_pos HlogZ Hlog2) HV
    rw [Real.log_mul (by norm_num) hℓ.ne'] at HL
    simp_rw [one_div]
    have H9 : (2+∑ p∈cutoffPrimes Z,(p:ℝ)⁻¹)≤9*U := by change Real.log (Real.log (Z:ℝ)/Real.log 2)≤Real.log 2+U at HL; linarith
    exact H9.trans (by linarith [Real.add_one_le_exp (10*U)])
  have hHH : ((H+1:ℕ):ℝ)≤Real.exp (A₁*U*w) := by
    let X := 8*((C+P:ℕ)+1)*Real.log L
    have hlogL : 0≤Real.log (L:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤L))
    have hlogL' := Real.log_le_log (show (0:ℝ)<L by exact_mod_cast (by omega : 0<L)) hLℓ
    have hX : 0≤X := by dsimp[X]; positivity
    have HH := Nat.ceil_lt_add_one (show 0≤Real.exp X by positivity)
    have hH2 : ((H+1:ℕ):ℝ)≤3*Real.exp X := by
      have H1 := Real.exp_le_exp.mpr hX
      rw [Real.exp_zero] at H1
      change H=⌈Real.exp X⌉₊ at hH
      rw [hH]
      push_cast
      linarith
    have HX : X≤(8*((C:ℝ)+7))*U*w := by
      have H₁ : ((C+P:ℕ):ℝ)+1≤((C:ℝ)+7)*w := by
        push_cast
        change (P:ℝ)≤6*w at hP
        have H₂ := mul_le_mul_of_nonneg_left hw (show 0≤(C:ℝ)+1 by positivity)
        linarith
      have H₂ := mul_le_mul H₁ hlogL' hlogL (show 0≤((C:ℝ)+7)*w by positivity)
      dsimp [X,U] at *
      nlinarith
    have H3 : 3≤Real.exp (3*U*w) := by
      have Huw := mul_le_mul hw hU (by norm_num : (0:ℝ)≤1) (show 0≤w by linarith)
      linarith [Real.add_one_le_exp (3*U*w)]
    have HE := mul_le_mul H3 (Real.exp_le_exp.mpr HX) (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add] at HE
    apply hH2.trans (HE.trans_eq ?_)
    unfold A₁
    congr 1
    ring
  have HP := pratt_pattern_sum_of_exp_budgets (2*k) K H U w
    (∑ p∈cutoffPrimes Z,1/(p:ℝ)) hU0.le hw (Finset.sum_nonneg fun _ _=>by positivity)
    A₁ A₂ A₃ 10 (by dsimp [A₁]; positivity) (by dsimp[A₂]; positivity)
    (by dsimp[A₃,A₂]; positivity) (by norm_num) hHH hK2 hTK Hprime
  apply HP.trans_eq
  unfold prattPatternLossConstant A₁ A₂ A₃
  congr 1
  push_cast
  ring

#print axioms pratt_actual_pattern_exponential
end
end Pratt
