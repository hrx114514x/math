import Suite.PrattResumeLabelDepthVarianceCoefficient
import Suite.PrattResumeLabelDepthSquareBase
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_labels_depth_variance_coeff_bound (H : PrattLabelsExternalH) (c : ℝ) :
    ∃ K : ℝ,0<K ∧ ∀ z : ℂ,‖z‖≤1→7/8≤z.re→∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      |prattLabelVarianceLeading z g c|≤K := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_near_second_moment H
  obtain ⟨L,hL,HL⟩:=pratt_labels_depth_near_all_model H
  obtain ⟨R,HR⟩:=eventually_atTop.mp (HK.and (eventually_ge_atTop (1:ℝ)))
  have hR : 1≤R := (HR R le_rfl).2
  have hR₀ : 0<R := by linarith
  let J := 4*B^2*Real.log 2*(1+R)+K*R^(3/5:ℝ)
  have hJ : 0<J := by unfold J; positivity
  refine ⟨J+2*|c| * L+c^2,by positivity,?_⟩
  intro z hz hZ g hg
  let F := prattLabelDepthGenerating z g
  let V := prattLabelDepthNearSecondCoeff z z g g
  let C := prattLabelDepthLeadingCoefficient z F
  let S := prattLabelDepthMean (fun p=>F p*star (F p)) R
  let X := (R:ℂ)^(z+star z-1)
  have hF (q : ℕ) (hq : q.Prime) : ‖F q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hY (q : ℕ) (hq : q.Prime) : ‖F q*star (F q)‖≤B^2*Real.log (q:ℝ)^2 := by
    have hl : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
    rw [norm_mul,norm_star]
    exact (mul_le_mul (hF q hq) (hF q hq) (norm_nonneg _) (mul_nonneg hB.le hl)).trans_eq (by ring)
  have hS : ‖S‖≤4*B^2*Real.log 2*(1+R) :=
    pratt_label_depth_square_base_mean _ B hB hY R hR₀.le
  have hV : ‖S-V*X‖≤K*R^(3/5:ℝ) := (HR R le_rfl).1 z z hz hz hZ hZ g g hg hg
  have hX : 1≤‖X‖ := by
    unfold X
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR₀,Complex.sub_re,Complex.add_re,Complex.one_re]
    have hStar : (star z).re=z.re := by rw [Complex.star_def]; exact Complex.conj_re z
    rw [hStar]
    exact Real.one_le_rpow hR (by linarith)
  have hV' : ‖V‖≤J := by
    have hh : ‖V*X‖≤J := by
      rw [show V*X=S-(S-V*X) by ring]
      exact (norm_sub_le _ _).trans (add_le_add hS hV)
    rw [norm_mul] at hh
    exact (le_mul_of_one_le_right (norm_nonneg _) hX).trans hh
  have hC : ‖C‖≤L := (HL z hz hZ g hg).1
  have hXC : |(z*C).re|≤L := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul]
    exact (mul_le_mul hz hC (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  change |V.re-2*c*(z*C).re+c^2|≤_
  refine (abs_add _ _).trans (add_le_add (abs_sub _ _) (by rw [abs_of_nonneg (sq_nonneg _)]))
    |>.trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add_right (add_le_add ((Complex.abs_re_le_norm _).trans hV')
    (mul_le_mul_of_nonneg_left hXC (by positivity))) _

#print axioms pratt_labels_depth_variance_coeff_bound
end
end Pratt
