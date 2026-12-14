import Suite.PrattResumeLabelDepthMixedRecurrenceFull
import Suite.PrattResumeLabelDepthNearPairMoment
import Suite.PrattResumeLabelDepthShiftedStability
import Suite.PrattResumeLabelDepthSquareBase
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelDepthNearSecondCoeff (z w : ℂ) (g h : ℕ→ℝ) : ℂ :=
  (z+star w)*((z*star w)*prattLabelDepthNearPairCoeff z w g h/(z+star w-z*star w))

theorem pratt_labels_depth_near_second_moment (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,∀ z w : ℂ, ‖z‖≤1→‖w‖≤1→7/8≤z.re→7/8≤w.re →
      ∀ g h : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      ‖prattLabelDepthMean (fun p=>prattLabelDepthGenerating z g p*
          star (prattLabelDepthGenerating w h p)) u-
        prattLabelDepthNearSecondCoeff z w g h*(u:ℂ)^(z+star w-1)‖≤K*u^(3/5:ℝ) := by
  let B := 2/Real.log 2
  let s : ℝ := 3/5
  have hB : 0<B := by unfold B; positivity
  have hs : 0<s := by norm_num [s]
  obtain ⟨J,hJ,HJ⟩ := pratt_labels_depth_full_renewal H (9/20) s
    (by norm_num) (by norm_num) (by norm_num [s])
  obtain ⟨A,hA,HA⟩ := pratt_labels_depth_near_pair_model H
  obtain ⟨D,hD,HD⟩ := pratt_label_depth_model_variation B hB
  obtain ⟨R,HR⟩ := eventually_atTop.mp (HJ.and (eventually_ge_atTop (1:ℝ)))
  have hR : 1≤R := (HR R le_rfl).2
  have hR₀ : 0<R := by linarith
  let L := J+A
  let T := (4/3:ℝ)*(A+4*D^2)
  let Q := (4*B^2*Real.log 2*(1+R))*R+T*R^2
  have hL : 0≤L := by unfold L; positivity
  have hT : 0≤T := by unfold T; positivity
  have hQ : 0≤Q := by unfold Q; positivity
  refine ⟨Q+L/s+L+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with u hu
  intro z w hz hw hZ hW g h hg hh
  let F := prattLabelDepthGenerating z g
  let G := prattLabelDepthGenerating w h
  let Y := fun p=>F p*star (G p)
  let b := z*star w
  let ell := z+star w
  let a := prattLabelDepthNearPairCoeff z w g h
  let c := prattLabelDepthNearSecondCoeff z w g h
  let P (v : ℝ) := prattLabelComplexAllPairsModel ⌊Real.exp v⌋₊ F G
  have hb : ‖b‖≤1 := by
    unfold b
    rw [norm_mul,norm_star]
    exact (mul_le_mul hz hw (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hwR : (star w).re=w.re := by rw [Complex.star_def]; exact Complex.conj_re w
  have hell : 7/4≤ell.re := by unfold ell; rw [Complex.add_re,hwR]; linarith
  have hbR : b.re≤1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hb)
  have hellb : 3/4≤‖ell-b‖ := by
    have H : 3/4≤(ell-b).re := by rw [Complex.sub_re]; linarith
    exact H.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hell₀ : ell≠0 := by intro H; rw [H,Complex.zero_re] at hell; norm_num at hell
  have hellb₀ : ell-b≠0 := by intro H; rw [H,norm_zero] at hellb; norm_num at hellb
  have hc : c/ell=b*a/(ell-b) := by
    change ell*(b*a/(ell-b))/ell=b*a/(ell-b)
    field_simp [hell₀]
    <;> ring
  have hc' : c-b*c/ell=b*a := by
    rw [show b*c/ell=b*(c/ell) by ring,hc]
    unfold c prattLabelDepthNearSecondCoeff
    change ell*(b*a/(ell-b))-b*(b*a/(ell-b))=b*a
    field_simp [hellb₀]
    ring
  have hF (q : ℕ) (hq : q.Prime) : ‖F q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound w hw h hh q hq).trans (pratt_label_vertices_log_upper q hq)
  have hP₁ : ‖P 1‖≤4*D^2 := by
    have H₀ := HD 1 (by norm_num) F hF
    have H₁ (v : ℝ) (hv : v∈Icc 0 (1:ℝ)) : ‖prattLabelDepthModel G v‖≤2*D :=
      ((norm_sum_le _ _).trans (HD v hv.1 G hG)).trans
        (by nlinarith only [mul_nonneg hD.le (show 0≤1-v by linarith [hv.2])])
    have H₂ := pratt_label_depth_pair_uniform_bound (u:=1) (by norm_num) (by positivity) F G H₀ H₁
    exact H₂.trans_eq (by ring)
  have hA₁ : ‖P 1-a‖≤A := by
    have H₀ := HA 1 le_rfl z w hz hw hZ hW g h hg hh
    change ‖P 1-a*((1:ℝ):ℂ)^(star w+z)‖≤A*(1:ℝ)^(8/5:ℝ) at H₀
    simpa using H₀
  have hAbsA : ‖a‖≤A+4*D^2 := by
    rw [show a=P 1-(P 1-a) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add hP₁ hA₁).trans_eq (add_comm _ _))
  have hAbsC : ‖c/ell‖≤T := by
    rw [hc,norm_div,norm_mul]
    have hbA : ‖b‖*‖a‖≤A+4*D^2 :=
      (mul_le_mul hb hAbsA (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    refine ((div_le_div_of_nonneg_right hbA (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hellb)).trans_eq ?_
    unfold T
    ring
  have hErr (v : ℝ) (hv : R≤v) :
      ‖prattLabelDepthError b Y v-(c-b*c/ell)*prattLabelDepthFactor (ell-1) v‖≤L*v^s := by
    have hv₀ : 0<v := hR₀.trans_le hv
    let I := prattLabelDepthPrimitive Y v
    let V := prattLabelDepthMean Y v
    have HV : ‖V-b*((I+P v)/(v:ℂ))‖≤J*v^s := (HR v hv).1 z w hz hw g h hg hh
    have HP : ‖P v-a*prattLabelDepthFactor ell v‖≤A*v^(8/5:ℝ) := by
      rw [pratt_label_depth_factor_eq_cpow ell hv₀,show ell=star w+z by unfold ell; ring]
      exact HA v (hR.trans hv) z w hz hw hZ hW g h hg hh
    have HE : ‖b*((P v-a*prattLabelDepthFactor ell v)/(v:ℂ))‖≤A*v^s := by
      rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv₀]
      refine (mul_le_mul hb (div_le_div_of_nonneg_right HP hv₀.le)
        (by positivity) zero_le_one).trans_eq ?_
      rw [one_mul,show (8/5:ℝ)=s+1 by norm_num [s],Real.rpow_add hv₀,Real.rpow_one]
      field_simp [hv₀.ne']
      ring
    change ‖V-b*I/(v:ℂ)-(c-b*c/ell)*prattLabelDepthFactor (ell-1) v‖≤_
    rw [hc',←pratt_label_depth_factor_divide ell v hv₀]
    rw [show V-b*I/(v:ℂ)-(b*a)*(prattLabelDepthFactor ell v/(v:ℂ))=
      (V-b*((I+P v)/(v:ℂ)))+b*((P v-a*prattLabelDepthFactor ell v)/(v:ℂ)) by ring]
    exact (norm_add_le _ _).trans ((add_le_add HV HE).trans_eq (by unfold L; ring))
  have hY (q : ℕ) (hq : q.Prime) : ‖Y q‖≤B^2*Real.log (q:ℝ)^2 := by
    have hl : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
    unfold Y
    rw [norm_mul,norm_star]
    exact (mul_le_mul (hF q hq) (hG q hq) (norm_nonneg _) (mul_nonneg hB.le hl)).trans_eq (by ring)
  have hQ' : ‖prattLabelDepthPrimitive Y R-c/ell*prattLabelDepthFactor ell R‖≤Q := by
    have hrZ : z.re≤1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hz)
    have hrW : w.re≤1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hw)
    have hi : ‖prattLabelDepthFactor ell R‖≤R^2 := by
      rw [pratt_label_depth_factor_norm ell R hR₀,←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hR (by unfold ell; rw [Complex.add_re,hwR]; linarith)
    have hAux : ‖c/ell*prattLabelDepthFactor ell R‖≤T*R^2 := by
      rw [norm_mul]
      exact mul_le_mul hAbsC hi (norm_nonneg _) hT
    exact (norm_sub_le _ _).trans (add_le_add
      (pratt_label_depth_square_base_primitive Y B hB hY R hR₀.le) hAux)
  have hNow := pratt_label_depth_shifted_renewal_stability Y b c ell hb hell₀ s R L hs hR hL hErr u hu
  rw [pratt_label_depth_factor_eq_cpow (ell-1) (hR₀.trans_le hu)] at hNow
  exact hNow.trans (mul_le_mul_of_nonneg_right (by linarith [hQ'])
    (Real.rpow_nonneg (hR₀.trans_le hu).le _))

#print axioms pratt_labels_depth_near_second_moment
end
end Pratt
