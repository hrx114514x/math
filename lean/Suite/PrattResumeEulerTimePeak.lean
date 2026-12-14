import Suite.PrattResumeEulerSourceTimes

namespace Pratt
noncomputable section
set_option maxHeartbeats 4000000

theorem pratt_time_product_stable (n K : ℕ) (hn : 0<n) (hK : n≤K) :
    prattPhiProduct n=∏ k∈Finset.range K,phiAt n k := by
  unfold prattPhiProduct
  apply Finset.prod_subset (Finset.range_mono hK)
  intro k _ hk
  exact pratt_phiAt_one_of_le n hn k (by simpa using hk)

/-- The paper's parent-count certificate really supplies the peak
valuation, including the floor and upper endpoint 2L^a. Distinct
parents are required, not disjoint paths to a common parent. -/
theorem pratt_euler_time_peak_from_distinct_parents
    (n k q : ℕ) (a ε T : ℝ) (hn : 0<n)
    (hq : q∈prattEulerTimePrimeBand a T)
    (hT : 0≤T) (hβ : ε/4≤1-a)
    (hLarge : (4:ℝ)≤Real.exp ((ε/8)*T))
    (P : Finset ℕ) (hP : P⊆(phiAt n k).primeFactors)
    (hCong : ∀ p∈P,q∣p-1)
    (hCard : ⌊Real.exp ((1-ε/8)*T)/(q:ℝ)⌋₊≤P.card) :
    Real.exp ((1-a-ε/4)*T)≤(prattEulerV n q (k+1):ℝ) := by
  obtain ⟨hqp,_,hqu⟩ := (pratt_euler_time_prime_band_mem a T q).mp hq
  have hq0 : (0:ℝ)<q := by exact_mod_cast hqp.pos
  let V := Real.exp ((1-a-ε/4)*T)
  let Y := Real.exp ((1-ε/8)*T)
  have hV1 : 1≤V := Real.one_le_exp (mul_nonneg (by linarith) hT)
  have hBB : 2*V≤Y/(q:ℝ) := by
    apply (le_div_iff₀ hq0).mpr
    have H := mul_le_mul_of_nonneg_left hqu (by positivity : 0≤2*V)
    have H' := mul_le_mul_of_nonneg_left hLarge (by positivity : 0≤V*Real.exp (a*T))
    have HE : (V*Real.exp (a*T))*Real.exp ((ε/8)*T)=Y := by
      unfold V Y
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      ring
    rw [HE] at H'
    nlinarith only [H,H']
  have hF := Nat.lt_floor_add_one (Y/(q:ℝ))
  have HE : V≤(⌊Y/(q:ℝ)⌋₊:ℝ) := by linarith only [hV1,hBB,hF]
  have hAMP := distinct_parents_amplify (phiAt_pos hn k).ne' hqp P hP hCong
  rw [←phiAt_step] at hAMP
  exact HE.trans (by exact_mod_cast hCard.trans hAMP)

#print axioms pratt_time_product_stable
#print axioms pratt_euler_time_peak_from_distinct_parents
end
end Pratt
