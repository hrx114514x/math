import Suite.PrattResumeLabelDepthGeneratingMean
import Suite.PrattResumeLabelDepthPairBound
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_depth_factor_eq_cpow (z : ℂ) {u : ℝ} (hu : 0<u) :
    prattLabelDepthFactor z u=(u:ℂ)^z := by
  unfold prattLabelDepthFactor
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ←Complex.ofReal_log hu.le,mul_comm]

theorem pratt_label_depth_cpow_star {u : ℝ} (hu : 0≤u) (z : ℂ) :
    star ((u:ℂ)^z)=(u:ℂ)^(star z) := by
  have hArg : Complex.arg (u:ℂ)≠Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hu]
    exact Real.pi_pos.ne
  simp only [Complex.star_def]
  rw [Complex.cpow_conj _ _ hArg,Complex.conj_ofReal]

theorem pratt_labels_depth_near_all_model (H : PrattLabelsExternalH) :
    ∃ K : ℝ, 0<K ∧
    ∀ z : ℂ, ‖z‖≤1→7/8≤z.re→∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      let G := prattLabelDepthGenerating z g
      let C := prattLabelDepthLeadingCoefficient z G
      ‖C‖≤K ∧ ∀ v≥0,‖prattLabelDepthModel G v-C*(v:ℂ)^z‖≤K*(1+v)^(3/5:ℝ) := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨L,hL,HL⟩:=pratt_label_depth_model_variation B hB
  obtain ⟨A,hA,HA⟩:=pratt_labels_depth_generating_mean_near_arc H (2/5) (by norm_num) (by norm_num)
  let M := 5*L+A*(4:ℝ)^(3/5:ℝ)
  let K := 5*L+4*M+A+M
  have hM : 0<M := by unfold M; positivity
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro z hz hZ g hg G C
  have hZ₀ : 0<z.re := by linarith
  have hzR : z.re≤1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hz)
  have hG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hTot (v : ℝ) (hv : 0≤v) : ‖prattLabelDepthModel G v‖≤L*(1+v) :=
    (norm_sum_le _ _).trans (HL v hv G hG)
  have hA4 := (HA 4 le_rfl z hz hZ g hg).1
  change ‖prattLabelDepthModel G 4-C*prattLabelDepthFactor z 4‖≤A*(4:ℝ)^(1-2/5:ℝ) at hA4
  rw [show (1-2/5:ℝ)=3/5 by norm_num] at hA4
  have hCP : ‖C*prattLabelDepthFactor z 4‖≤M := by
    rw [show C*prattLabelDepthFactor z 4=prattLabelDepthModel G 4-
      (prattLabelDepthModel G 4-C*prattLabelDepthFactor z 4) by ring]
    refine (norm_sub_le _ _).trans ((add_le_add (hTot 4 (by norm_num)) hA4).trans_eq ?_)
    unfold M
    norm_num
    ring
  have hC : ‖C‖≤M := by
    rw [norm_mul,pratt_label_depth_factor_norm z 4 (by norm_num)] at hCP
    exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow (by norm_num) hZ₀.le)).trans hCP
  refine ⟨hC.trans (by unfold K; linarith),?_⟩
  intro v hv
  by_cases hv₄ : 4≤v
  · have H₄ := (HA v hv₄ z hz hZ g hg).1
    change ‖prattLabelDepthModel G v-C*prattLabelDepthFactor z v‖≤A*v^(1-2/5:ℝ) at H₄
    rw [pratt_label_depth_factor_eq_cpow z (by linarith),show (1-2/5:ℝ)=3/5 by norm_num] at H₄
    refine H₄.trans (mul_le_mul ?_ ?_ (by positivity) hK.le)
    · unfold K
      linarith
    · exact Real.rpow_le_rpow hv (by linarith) (by norm_num)
  · have hV₄ : v≤4 := le_of_not_ge hv₄
    have hvP : ‖(v:ℂ)^z‖≤4 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hv hZ₀.ne']
      refine (Real.rpow_le_rpow hv hV₄ hZ₀.le).trans ?_
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) hzR
    have HH : ‖C*(v:ℂ)^z‖≤4*M := by
      rw [norm_mul]
      exact (mul_le_mul hC hvP (norm_nonneg _) hM.le).trans_eq (mul_comm _ _)
    have hSmall : ‖prattLabelDepthModel G v‖≤5*L :=
      (hTot v hv).trans (by nlinarith only [mul_nonneg hL.le (show 0≤4-v by linarith)])
    exact (norm_sub_le _ _).trans ((add_le_add hSmall HH).trans
      ((show 5*L+4*M≤K by unfold K; linarith).trans
        (le_mul_of_one_le_right hK.le (Real.one_le_rpow (by linarith) (by norm_num)))))

#print axioms pratt_label_depth_factor_eq_cpow
#print axioms pratt_label_depth_cpow_star
#print axioms pratt_labels_depth_near_all_model
end
end Pratt
