import Suite.PrattResumeIteratesSeedKernelIntegral
import Suite.PrattResumeIteratesSeedSpreadParams

namespace Pratt
open Filter MeasureTheory
open scoped Topology Interval
noncomputable section

/-- Exact source fixed spread choice: both gain integrals exceed 10,
with the same θ and genuinely opposite endpoint placements. -/
theorem pratt_seed_two_spreads_actual_gain (lo hi γ : ℝ)
    (hlo : 0<lo) (hhi : 0<hi) (hγ : 0<γ)
    (hFlo : γ<lo*(1-Real.log lo)) (hFhi : γ<hi*(1-Real.log hi)) :
    ∃ θ : ℝ, 0<θ ∧ θ<1 ∧
      (∃ (K : ℕ) (a b : ℝ), 2≤K ∧ 0<b ∧ b<a ∧ a<θ^K ∧
        a<Real.exp (-(K:ℝ)/lo) ∧
        10 < ∫ u : ℝ in b..a, u^(γ-1)*((Real.log (θ^K/u))^(K-1)/((K-1).factorial:ℝ))) ∧
      (∃ (K : ℕ) (a b : ℝ), 2≤K ∧ 0<b ∧ b<a ∧ a<θ^K ∧
        Real.exp (-(K:ℝ)/hi)<b ∧
        10 < ∫ u : ℝ in b..a, u^(γ-1)*((Real.log (θ^K/u))^(K-1)/((K-1).factorial:ℝ))) := by
  obtain ⟨θ,w₁,w₂,v₁,v₂,hθ,hθ1,hwl,hw,hv,hvh,hαw,hαv,hβw,hβv⟩ :=
    pratt_seed_two_spread_parameters lo hi γ hlo hhi hFlo hFhi
  have H (u v : ℝ) (huv : u<v) (hα : 0<u+Real.log θ)
      (hβ : 0<1+Real.log (u+Real.log θ)-γ*u) :
      ∃ n : ℕ, 1≤n ∧ 10 < ∫ x : ℝ in Real.exp (-((n:ℝ)+1)*v)..Real.exp (-((n:ℝ)+1)*u),
           x^(γ-1)*((Real.log (θ^(n+1)/x))^n/(n.factorial:ℝ)) := by
    have hInf := pratt_seed_spread_integral_growth θ γ u v hθ hγ huv hα hβ
    exact ((eventually_ge_atTop (1:ℕ)).and (hInf.eventually_gt_atTop 10)).exists
  have hCut (n : ℕ) (u v : ℝ) (huv : u<v) (hα : 0<u+Real.log θ) :
      let a := Real.exp (-((n:ℝ)+1)*u)
      let b := Real.exp (-((n:ℝ)+1)*v)
      0<b ∧ b<a ∧ a<θ^(n+1) := by
    dsimp only
    have hn : 0<(n:ℝ)+1 := by positivity
    refine ⟨Real.exp_pos _,Real.exp_lt_exp.mpr (by nlinarith only [mul_pos hn (sub_pos.mpr huv)]),?_⟩
    rw [←Real.exp_log (pow_pos hθ _),Real.log_pow,Nat.cast_succ,Real.exp_lt_exp]
    nlinarith only [mul_pos hn hα]
  refine ⟨θ,hθ,hθ1,?_,?_⟩
  · obtain ⟨n,hn,hGain⟩ := H w₁ w₂ hw hαw hβw
    obtain ⟨hb,hba,hA⟩ := hCut n w₁ w₂ hw hαw
    refine ⟨n+1,Real.exp (-((n:ℝ)+1)*w₁),Real.exp (-((n:ℝ)+1)*w₂),by omega,hb,hba,hA,?_,?_⟩
    · rw [Nat.cast_succ,Real.exp_lt_exp]
      have I := mul_lt_mul_of_pos_left hwl (show 0<(n:ℝ)+1 by positivity)
      rw [mul_one_div] at I
      rw [neg_div,neg_mul]
      exact neg_lt_neg I
    · simpa only [Nat.add_sub_cancel] using hGain
  · obtain ⟨n,hn,hGain⟩ := H v₁ v₂ hv hαv hβv
    obtain ⟨hb,hba,hA⟩ := hCut n v₁ v₂ hv hαv
    refine ⟨n+1,Real.exp (-((n:ℝ)+1)*v₁),Real.exp (-((n:ℝ)+1)*v₂),by omega,hb,hba,hA,?_,?_⟩
    · rw [Nat.cast_succ,Real.exp_lt_exp]
      have I := mul_lt_mul_of_pos_left hvh (show 0<(n:ℝ)+1 by positivity)
      rw [mul_one_div] at I
      rw [neg_div,neg_mul]
      exact neg_lt_neg I
    · simpa only [Nat.add_sub_cancel] using hGain

#print axioms pratt_seed_two_spreads_actual_gain
end
end Pratt
