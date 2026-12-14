import Suite.PrattResumeLabelDepthNearSecondMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1150000

theorem pratt_label_depth_weighted_log_integral (n : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1,t^(n+1)*(-Real.log t))=1/((n:ℝ)+2)^2 := by
  let d := (n:ℝ)+2
  let A (t : ℝ) := t^(n+2)*(-Real.log t/d+1/d^2)
  have hd : 0<d := by unfold d; positivity
  have hint : IntervalIntegrable (fun t : ℝ=>t^(n+1)*(-Real.log t)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).neg
    simpa only [mul_comm] using h.mul_continuousOn (continuous_id.pow (n+1)).continuousOn
  have hDeriv (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
      HasDerivAt A (t^(n+1)*(-Real.log t)) t := by
    have h₀ := ((hasDerivAt_id t).pow (n+2)).mul
      ((((Real.hasDerivAt_log ht.1.ne').neg).div_const d).add_const (1/d^2))
    convert h₀ using 1
    simp only [id_eq,pow_succ' t (n+1),show n+2-1=n+1 by omega,
      Nat.cast_add,Nat.cast_ofNat, mul_one]
    change t^(n+1)*(-Real.log t)=
      d*t^(n+1)*(-Real.log t/d+1/d^2)+t*(t^(n+1))*(-t⁻¹/d)
    field_simp [hd.ne',ht.1.ne'] <;> ring
  have hA0 : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hLog₀ := tendsto_log_mul_rpow_nhdsGT_zero (r:=(n:ℝ)+2) (by positivity)
    have hLog : Tendsto (fun t : ℝ=>Real.log t*t^(n+2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hd : (n:ℝ)+2=((n+2:ℕ):ℝ) := by push_cast; rfl
      simpa only [hd,Real.rpow_natCast] using hLog₀
    have hPow : Tendsto (fun t : ℝ=>t^(n+2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h := ((continuous_id.pow (n+2)).tendsto (0:ℝ))
      simpa only [id_eq,zero_pow (show n+2≠0 by omega)] using tendsto_nhdsWithin_of_tendsto_nhds h
    have h := ((hLog.neg.div_const d).add (hPow.mul_const (1/d^2)))
    convert h using 1
    · ext t; unfold A; ring
    · simp
  have hA1 : Tendsto A (𝓝[<] (1:ℝ)) (𝓝 (1/d^2)) := by
    have hA : ContinuousAt A 1 := by
      unfold A
      exact ((continuous_id.pow _).continuousAt).mul
        (((Real.continuousAt_log one_ne_zero).neg.div_const d).add continuousAt_const)
    have he : A 1=1/d^2 := by simp [A]
    rw [←he]
    exact tendsto_nhdsWithin_of_tendsto_nhds hA.tendsto
  simpa only [sub_zero,d] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (a:=0) (b:=1) (f:=A) (fa:=0) (fb:=1/d^2) zero_lt_one hDeriv hint hA0 hA1

#print axioms pratt_label_depth_weighted_log_integral
end
end Pratt
