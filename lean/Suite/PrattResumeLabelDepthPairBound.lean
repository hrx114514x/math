import Suite.PrattResumeLabelDepthPairPrefix
import Suite.PrattResumeLabelPrimeIntervalAny
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_depth_model_variation (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ, 0<K ∧ ∀ u≥0, ∀ F : ℕ→ℂ,
    (∀ q,q.Prime → ‖F q‖≤B*Real.log (q:ℝ)) →
    (∑ q∈prattLabelExpPrimeCut u,‖F q/(((q:ℝ):ℂ)-1)‖)≤K*(1+u) := by
  obtain ⟨K,hK,HK⟩:=pratt_label_log_interval_any
  refine ⟨B*K,by positivity,?_⟩
  intro u hu F hF
  let P := prattLabelExpPrimeCut u
  have hP (q : ℕ) (hq : q∈P) : q.Prime ∧ 0<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤u := by
    obtain ⟨hq,hp⟩:=Finset.mem_filter.mp hq
    have hq₀ : 0<(q:ℝ) := by exact_mod_cast hp.pos
    have hq₁ : (1:ℝ)<q := by exact_mod_cast hp.one_lt
    have hn := (Finset.mem_Icc.mp hq).2
    exact ⟨hp,Real.log_pos hq₁,
      Real.exp_le_exp.mp ((Real.exp_log hq₀).le.trans ((Nat.le_floor_iff (Real.exp_pos u).le).mp hn))⟩
  have hTerm (q : ℕ) (hq : q∈P) :
      ‖F q/(((q:ℝ):ℂ)-1)‖≤B*(Real.log (q:ℝ)/((q:ℝ)-1)) := by
    have hq₁ : (1:ℝ)<q := by exact_mod_cast (hP q hq).1.one_lt
    rw [norm_div,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hq₁),←mul_div_assoc]
    exact div_le_div_of_nonneg_right (hF q (hP q hq).1) (sub_pos.mpr hq₁).le
  refine (Finset.sum_le_sum hTerm).trans ?_
  rw [←Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using HK P 0 u hu hP) hB.le

theorem pratt_label_depth_pair_uniform_bound
    {u K M : ℝ} (hu : 0≤u) (hM : 0≤M) (F G : ℕ→ℂ)
    (hF : (∑ q∈prattLabelExpPrimeCut u,‖F q/(((q:ℝ):ℂ)-1)‖)≤K)
    (hG : ∀ v∈Set.Icc 0 u,‖prattLabelDepthModel G v‖≤M) :
    ‖prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊ F G‖≤K*M := by
  rw [pratt_label_depth_pair_prefix]
  refine (norm_sum_le _ _).trans ?_
  have hPt (q : ℕ) (hq : q∈prattLabelExpPrimeCut u) :
      ‖F q/(((q:ℝ):ℂ)-1)*star (prattLabelDepthModel G (u-Real.log (q:ℝ)))‖≤
        ‖F q/(((q:ℝ):ℂ)-1)‖*M := by
    obtain ⟨hq,hp⟩:=Finset.mem_filter.mp hq
    have hq₀ : 0<(q:ℝ) := by exact_mod_cast hp.pos
    have hq₁ : (1:ℝ)≤q := by exact_mod_cast hp.pos
    have hn := (Finset.mem_Icc.mp hq).2
    have hv : Real.log (q:ℝ)≤u :=
      Real.exp_le_exp.mp ((Real.exp_log hq₀).le.trans ((Nat.le_floor_iff (Real.exp_pos u).le).mp hn))
    rw [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_left (hG _ ⟨sub_nonneg.mpr hv,sub_le_self _ (Real.log_nonneg hq₁)⟩)
      (norm_nonneg _)
  exact (Finset.sum_le_sum hPt).trans (by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hF hM)

#print axioms pratt_label_depth_model_variation
#print axioms pratt_label_depth_pair_uniform_bound
end
end Pratt
