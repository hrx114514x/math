import Suite.PPTV23PoissonMoments

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

theorem poisson_lower_times_poly (a K : ℝ) (a0 : 0<a) (k0 : 0<K) (p : ℕ) :
    K^p*Real.exp (-(a*K)) ≤ ((p+1).factorial:ℝ)/(a^(p+1)*K) := by
  have y : 0<a*K := mul_pos a0 k0
  have hp : 0<((p+1).factorial:ℝ) := by positivity
  have hterm : (a*K)^(p+1)/((p+1).factorial:ℝ)≤Real.exp (a*K) := by
    rw [real_exp_series]
    exact (NormedSpace.expSeries_div_summable ℝ _).le_tsum _ (fun _ _ => by positivity)
  have h : Real.exp (-(a*K)) ≤ ((p+1).factorial:ℝ)/(a*K)^(p+1) := by
    rw [Real.exp_neg,← inv_div]
    exact inv_anti₀ (div_pos (pow_pos y _) hp) hterm
  calc
    _ ≤ K^p*(((p+1).factorial:ℝ)/(a*K)^(p+1)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_pow,pow_succ K]
      field_simp
      ring

/-- Strong enough even with the deliberately coarse O(D^5) entrywise
partial-transpose norm estimate instead of the paper's O(D) bound. -/
theorem fast_clock_positive_reset_margin (η b γ : ℝ)
    (hη : 0<η) (hb : 0<b) (hg : 0<γ) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0≤K →
      0 < (1-Real.exp (-γ))/((K:ℝ)*b)-
        Real.exp (-γ)*((K:ℝ)*b)^5*poissonLowerMass ((1+η)*K) K := by
  let a := η^2/(4*(1+η/2))
  have ap : 0<a := by dsimp [a]; positivity
  have e : 0<1-Real.exp (-γ) := by
    rw [sub_pos,Real.exp_lt_one_iff]
    linarith
  let C : ℝ := Real.exp (-γ)*b^6*(Nat.factorial 7:ℝ)/a^7
  have C0 : 0<C := by dsimp [C]; positivity
  obtain ⟨K0,h0⟩ := exists_nat_gt (C/(1-Real.exp (-γ)))
  refine ⟨K0,fun K hK => ?_⟩
  have hK' : C/(1-Real.exp (-γ))<(K:ℝ) := h0.trans_le (by exact_mod_cast hK)
  have k0 : 0<(K:ℝ) := (by positivity : 0≤C/(1-Real.exp (-γ))).trans_lt hK'
  have HK : C/(K:ℝ)<1-Real.exp (-γ) := (div_lt_iff₀ k0).mpr (by
    have zz := (div_lt_iff₀ e).mp hK'
    nlinarith)
  have b0 : poissonLowerMass ((1+η)*K) K≤Real.exp (-(a*(K:ℝ))) := by
    simpa only [a,neg_mul] using fast_clock_lower_tail η hη K
  have ceiling := poisson_lower_times_poly a (K:ℝ) ap k0 6
  rw [sub_pos]
  apply (lt_div_iff₀ (mul_pos k0 hb)).mpr
  have A : Real.exp (-γ)*((K:ℝ)*b)^5*poissonLowerMass ((1+η)*K) K*((K:ℝ)*b) ≤
      Real.exp (-γ)*((K:ℝ)*b)^5*Real.exp (-(a*(K:ℝ)))*((K:ℝ)*b) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b0 (by positivity)) (by positivity)
  apply A.trans_lt
  apply lt_of_le_of_lt _ HK
  have h := mul_le_mul_of_nonneg_left ceiling (show 0≤Real.exp (-γ)*b^6 by positivity)
  dsimp only [C]
  convert h using 1 <;> ring

#print axioms fast_clock_positive_reset_margin
end
end LeanSuite.PPTSlot
