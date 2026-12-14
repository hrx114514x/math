import Suite.PrattResumePressureCriticalLambdaAFromU

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2300000

/-- Sending the manuscript's margins to zero, a strictly smaller
rate than ρ b is attained by one literal seed cutoff exponent A>1.
This does not identify that λ_A with the moment abscissa. -/
theorem pratt_critical_lambdaA_approach_rho_b {ρ : ℝ}
    (U : PrattCriticalGrowingTupleURho ρ) (hρ : 0<ρ) (a b : ℝ) (hb : 0<b)
    (ha : a<ρ*b)
    (H : ∀ᶠ r : ℕ in atTop, r.Prime → b*(height r:ℝ)≤Real.log (r:ℝ)) :
    ∃ A>1,(a:EReal)≤prattCriticalLambda A := by
  obtain ⟨C,hC,F⟩ := pratt_critical_lambdaA_lower_from_U U
  let t (n : ℕ) := 1/((n:ℝ)+1)
  let B (n : ℕ) := b*(1-2*t n)
  let j (n : ℕ) := (1-2*t n)*B n/(1+(t n)^2)
  have T : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have Bt : Tendsto B atTop (𝓝 b) := by
    simpa [B,t] using ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub
      (T.const_mul 2)).const_mul b
  have Jt : Tendsto j atTop (𝓝 b) := by
    have N := ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub
      (T.const_mul 2)).mul Bt
    have D := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).add (T.pow 2)
    simpa [j,t] using N.div D (by norm_num : (1:ℝ)+0^2≠0)
  have JT : Tendsto (fun n=>j n-t n) atTop (𝓝 b) := by simpa using Jt.sub T
  have RR : Tendsto (fun n=>ρ-t n-(t n)^2-t n) atTop (𝓝 ρ) := by
    simpa using (((tendsto_const_nhds : Tendsto (fun _ : ℕ=>ρ) atTop (𝓝 ρ)).sub T).sub
      (T.pow 2)).sub T
  have score : Tendsto (fun n=>(ρ-t n-(t n)^2-t n)*(j n-t n)-t n*Real.log C)
      atTop (𝓝 (ρ*b)) := by
    simpa [t] using (RR.mul JT).sub (T.mul_const (Real.log C))
  have M : Tendsto (fun n=>t n*j n) atTop (𝓝 0) := by simpa using T.mul Jt
  have S : ∀ᶠ n in atTop, t n<1/2 ∧ t n<ρ ∧ 0<B n ∧ 0<j n-t n ∧
      0<ρ-t n-(t n)^2-t n ∧ t n*j n<Real.log (3/2:ℝ) ∧
      a<(ρ-t n-(t n)^2-t n)*(j n-t n)-t n*Real.log C := by
    filter_upwards [T.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      T.eventually (gt_mem_nhds hρ),Bt.eventually (lt_mem_nhds hb),
      JT.eventually (lt_mem_nhds hb),RR.eventually (lt_mem_nhds hρ),
      M.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1:ℝ)<3/2))),
      score.eventually (lt_mem_nhds ha)] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  obtain ⟨n,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=S.exists
  have ht : 0<t n := by dsimp [t]; positivity
  have jpos : 0<j n := by linarith only [ht,h₄]
  have hAd : j n*(1+(t n)^2)<(1-t n)*B n := by
    unfold j
    rw [div_mul_cancel₀ _ (by positivity : (1+(t n)^2:ℝ)≠0)]
    exact mul_lt_mul_of_pos_right (by linarith only [ht]) h₃
  have hBudget : (t n)^2<(t n/j n)*Real.log (3/2:ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ jpos).mpr
    nlinarith only [mul_lt_mul_of_pos_left h₆ ht]
  refine ⟨1+(t n)^2,by nlinarith only [sq_pos_of_pos ht],?_⟩
  exact (show (a:EReal)≤(((ρ-t n-(t n)^2-t n)*(j n-t n)-t n*Real.log C:ℝ):EReal) by
      exact_mod_cast h₇.le).trans
    (F (t n) (j n) b (B n) ((t n)^2) (t n) (t n) ht (by linarith only [h₁])
      jpos hb h₃ (sq_pos_of_pos ht) ht (by linarith only [h₁]) h₂ ht (by linarith only [h₄])
      (by linarith only [h₅]) (by dsimp [B]; nlinarith only [mul_pos hb ht])
      hAd hBudget H)

#print axioms pratt_critical_lambdaA_approach_rho_b
end
end Pratt


