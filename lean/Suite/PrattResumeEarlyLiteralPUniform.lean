import Suite.PrattResumeEarlyLiteralP

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 3800000

/-- Uniform o(1) in the literal P-controlled bounded logarithmic window.
The same P exceptional set works for all endpoints a,b within the range. -/
theorem pratt_early_literal_P_bounded_row_uniform (P : PrattProgressionP) (η R D σ ε : ℝ)
    (hη : 0<η) (hη1 : η<1) (hR : 1+η<R) (hD : 0<D) (hσ : 0<σ) (hε : 0<ε) :
    ∃ K : ℝ,0≤K ∧ ∃ Q₀ : ℕ,∀ Q≥Q₀,
      ∃ E : Finset ℕ,
        E⊆((Finset.Icc (Q+1) (2*Q)).filter Nat.Prime) ∧
        (E.card:ℝ)≤K*(Q:ℝ)/(Real.log (Q:ℝ))^D ∧
        ∀ q, q.Prime → Q<q → q≤2*Q → q∉E → ∀ a n : ℕ,
          (q:ℝ)^(1+η)≤a → ((a+n:ℕ):ℝ)≤(q:ℝ)^R →
          (q:ℝ)*Real.log q^σ*prattEarlyProgressionWeighted q a n (fun y=>prattEarlyRowWeight σ y) ≤
            (∫ t : ℝ in (1+η)..R,t^(-σ-1))+ε := by
  obtain ⟨K,hK,Q₀,hP⟩ := pratt_early_literal_P_bounded_row P η R D σ hη hη1 hR hD hσ
  let U := 1/σ+2
  have hU : 0<U := by positivity
  let I := ∫ t : ℝ in (1+η)..R,t^(-σ-1)
  have hI : I≤1/σ := by
    unfold I
    rw [pratt_early_scaled_integral σ _ _ hσ (by linarith) hR.le]
    apply div_le_div_of_nonneg_right _ hσ.le
    have H := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num)
      (show (1:ℝ)≤1+η by linarith) (show -σ≤0 by linarith)
    rw [Real.one_rpow] at H
    exact (sub_le_self _ (Real.rpow_nonneg (by linarith : 0≤R) _)).trans H
  have hNat : Tendsto (fun Q : ℕ=>(Q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hSmall := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/20 by norm_num)).comp hLog
  have hC : 0<ε/((K+1)*U) := div_pos hε (mul_pos (by linarith) hU)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hSmall.eventually_lt_const hC)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hLog.eventually_ge_atTop (1:ℝ))
  refine ⟨K,hK,max Q₀ (max A B),?_⟩
  intro Q hQ
  have hQA : A≤Q := (le_max_left A B).trans ((le_max_right _ _).trans hQ)
  have hQB : B≤Q := (le_max_right A B).trans ((le_max_right _ _).trans hQ)
  obtain ⟨E,hE,hCard,hGood⟩ := hP Q ((le_max_left _ _).trans hQ)
  refine ⟨E,hE,hCard,?_⟩
  intro q hq hqQ hq2 hqE a n hLow hUp
  let u := Real.log (q:ℝ)
  let δ := K*u^(-(1/20:ℝ))
  have hL : (1:ℝ)≤Real.log (Q:ℝ) := hB Q hQB
  have hQpos : (0:ℝ)<Q := by
    by_cases H : Q=0
    · subst Q
      norm_num at hL
    · exact_mod_cast Nat.pos_of_ne_zero H
  have hLu : Real.log (Q:ℝ)≤u := Real.log_le_log hQpos (by exact_mod_cast hqQ.le)
  have hu : 1≤u := hL.trans hLu
  have hu0 : 0<u := by linarith
  have hδ : 0≤δ := by unfold δ; positivity
  have hqSmall : u^(-(1/20:ℝ))≤ε/((K+1)*U) := by
    apply (Real.rpow_le_rpow_of_nonpos (by linarith : 0<Real.log (Q:ℝ)) hLu (by norm_num)).trans
    exact (hA Q hQA).le
  have hδU : δ*U≤ε := by
    have HH := (le_div_iff₀ (mul_pos (by linarith : 0<K+1) hU)).mp hqSmall
    have H0 := mul_nonneg (Real.rpow_nonneg hu0.le (-(1/20:ℝ))) hU.le
    unfold δ
    nlinarith only [HH,H0]
  have Hrow := hGood q hq hqQ hq2 hqE a n hLow hUp
  change _≤(1+δ)*I+2*δ/u at Hrow
  have h2 : 2*δ/u≤2*δ := (div_le_iff₀ hu0).mpr (by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hu)])
  have hdi := mul_le_mul_of_nonneg_left hI hδ
  change _≤I+ε
  unfold U at hδU
  nlinarith only [Hrow,h2,hdi,hδU]

#print axioms pratt_early_literal_P_bounded_row_uniform
end
end Pratt
