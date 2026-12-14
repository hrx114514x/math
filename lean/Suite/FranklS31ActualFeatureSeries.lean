import Suite.FranklS31ActualNorm
import Suite.FranklS31FeatureGram

namespace FranklS31ActualFeatureSeries
open scoped Topology BigOperators
open Filter Set Finset Real
open FranklS31ActualNorm
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22ShiftEntropyConcave (v)
open FranklV22ShiftEntropySeries (coef)
open FranklV22YZLateSizeBiasedTwoPoint (site shiftedCoef size_biased_pair_limit)
open FranklV22ShiftMomentConcavity

noncomputable def alpha : ℝ := 91/100
noncomputable def V (z : ℝ) := -(1-z)*log (1-z)/z
noncomputable def rateFeature (x : ℝ) := A0 (alpha*x)-A0 x+log alpha
noncomputable def pen (z : ℝ) := scale*(1-V z)-z*(∑ j∈range 9,(fit (j+2):ℝ)*z^j)

theorem shifted_coef_shift (j : ℕ) :
    shiftedCoef (j+1)=1/(((j+2:ℕ):ℝ)*((j+1:ℕ):ℝ)) := by
  unfold shiftedCoef
  change coef (j+2)=_
  simp only [coef,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem A0_eq_V {z : ℝ} (hz : 0<z) : A0 z = -log z + V z := by
  unfold A0 V
  rw [bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  field_simp [hz.ne'] <;> ring

theorem site_eq {z : ℝ} (hz : 0<z) : site z=1/2-log z := by
  unfold site v
  field_simp [hz.ne']
  ring

theorem rate_power_limit {z : ℝ} (hz : z∈Set.Ioc (0:ℝ) 1) :
    Tendsto (fun n=>∑ j∈range n,shiftedCoef (j+1)*z^(j+1)) atTop (𝓝 (1-V z)) := by
  have H := (size_biased_pair_limit hz (show (1:ℝ)∈Set.Ioc 0 1 by norm_num [Set.mem_Ioc])).comp
    (tendsto_add_atTop_nat 1)
  have P := (tendsto_const_nhds (x:=site z+site 1)).sub H
  convert P using 1
  · ext n
    simp only [Function.comp_apply,mul_one]
    rw [sum_range_succ']
    simp [shiftedCoef,coef]
  · rw [mul_one,A0_eq_V hz.1,site_eq hz.1,site_eq (by norm_num : (0:ℝ)<1),log_one]
    ring

theorem actual_feature_series {x : ℝ} (hx : x∈Set.Ioc (0:ℝ) 1) :
    Tendsto (fun n=>∑ j∈range n,d (j+2)*x^(j+1)) atTop (𝓝 (rateFeature x)) := by
  have ha : 0<alpha := by norm_num [alpha]
  have ha' : alpha≤1 := by norm_num [alpha]
  have hax : alpha*x∈Set.Ioc (0:ℝ) 1 :=
    ⟨mul_pos ha hx.1,(mul_le_mul_of_nonneg_right ha' hx.1.le).trans (by simpa using hx.2)⟩
  have H := (rate_power_limit hx).sub (rate_power_limit hax)
  convert H using 1
  · ext n
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [d_eq,shifted_coef_shift,mul_pow]
    simp only [show j+2-1=j+1 by omega]
    unfold alpha
    ring
  · unfold rateFeature
    rw [A0_eq_V hax.1,A0_eq_V hx.1,log_mul ha.ne' hx.1.ne']
    ring

theorem fit_series_eventually (z : ℝ) :
    ∀ᶠ n : ℕ in atTop, (∑ j∈range n,(fit (j+2):ℝ)*z^(j+1)) =
      z*(∑ j∈range 9,(fit (j+2):ℝ)*z^j) := by
  filter_upwards [eventually_ge_atTop (9:ℕ)] with n hn
  have h9 : (∑ j∈range n,(fit (j+2):ℝ)*z^(j+1)) =
      ∑ j∈range 9,(fit (j+2):ℝ)*z^(j+1) := by
    symm
    apply sum_subset (fun j hj=>mem_range.mpr ((mem_range.mp hj).trans_le hn))
    intro j _ hj
    rw [fit_eq_zero_of_gt_ten (by have H : ¬j<9 := fun h=>hj (mem_range.mpr h); omega),Rat.cast_zero,zero_mul]
  rw [h9,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem actual_penalty_series {z : ℝ} (hz : z∈Set.Ioc (0:ℝ) 1) :
    Tendsto (fun n=>∑ j∈range n,c (j+2)*z^(j+1)) atTop (𝓝 (pen z)) := by
  have Hfit : Tendsto (fun n : ℕ=>∑ j∈range n,(fit (j+2):ℝ)*z^(j+1)) atTop
      (𝓝 (z*(∑ j∈range 9,(fit (j+2):ℝ)*z^j))) :=
    tendsto_const_nhds.congr' ((fit_series_eventually z).mono fun _ h=>h.symm)
  have H := ((rate_power_limit hz).const_mul scale).sub Hfit
  convert H using 1
  ext n
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [shifted_coef_shift]
  unfold c
  simp only [show j+2-1=j+1 by omega]
  ring

end FranklS31ActualFeatureSeries
#print axioms FranklS31ActualFeatureSeries.actual_feature_series
#print axioms FranklS31ActualFeatureSeries.actual_penalty_series
