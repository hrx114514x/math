import Suite.PrattResumeLabelDepthMixedGlobal
import Suite.PrattResumeLabelComplexSquareCorrection
import Suite.PrattResumeLabelGenericSquareBase
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2300000

/-- Actual real-cutoff mixed renewal recurrence underlying the depth and
fluctuation chapters. The distinct-prime triangular term is retained
literally, without silently adding its bounded equal-prime correction. -/
theorem pratt_labels_depth_mixed_renewal (H : PrattLabelsExternalH)
    (a d : ℝ) (ha : 0<a) (ha' : a<1/2) (hd : 1-a<d) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ (z w : ℂ),‖z‖≤1→‖w‖≤1→
      ∀ g h : ℕ→ℝ, (∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      let G := prattLabelDepthGenerating z g
      let F := prattLabelDepthGenerating w h
      let Y (p : ℕ) := G p*star (F p)
      ‖prattLabelDepthMean Y u-
        (z*star w)*((prattLabelDepthPrimitive Y u+
          prattLabelComplexOffDiagonalModel ⌊Real.exp u⌋₊ G F)/(u:ℂ))‖≤K*u^d := by
  let B := 2/Real.log 2
  let C := 8*B^2*Real.log 2
  have hB : 0<B := by unfold B; positivity
  have hC : 0≤C := by unfold C; positivity
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_mixed_global_model H a d ha ha' hd
  obtain ⟨L,hL,HL⟩:=pratt_label_log_square_correction (B^2) (sq_pos_of_pos hB)
  refine ⟨K+C+L,by positivity,?_⟩
  filter_upwards [HK,eventually_ge_atTop (1:ℝ)] with u HK hu
  intro z w hz hw g h hg hh
  let G := prattLabelDepthGenerating z g
  let F := prattLabelDepthGenerating w h
  let Y (p : ℕ) := G p*star (F p)
  have hU : 0<u := by linarith
  have hd₀ : 0≤d := by linarith
  have hY (q : ℕ) (hq : q.Prime) : ‖Y q‖≤B^2*(Real.log (q:ℝ))^2 := by
    have H₁ := (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
    have H₂ := (pratt_label_depth_generating_bound w hw h hh q hq).trans (pratt_label_vertices_log_upper q hq)
    have hl : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
    unfold Y
    rw [norm_mul,norm_star]
    exact (mul_le_mul H₁ H₂ (norm_nonneg _) (mul_nonneg hB.le hl)).trans_eq (by ring)
  have hR : ‖prattLabelDepthMean Y u‖≤C*u := by
    let D (p : ℕ) := B*Real.log (p:ℝ)
    let P := prattLabelExpPrimeCut u
    have hSq := pratt_label_generic_square_base D B hB
      (fun q hq=>by unfold D; rw [abs_of_nonneg (mul_nonneg hB.le (Real.log_nonneg (by exact_mod_cast hq.one_lt.le)))]) u hU.le
    change Real.exp (-u)*(∑ p∈P,(D p)^2)≤4*B^2*Real.log 2*(1+u) at hSq
    have hQ : (∑ p∈P,‖Y p‖)≤∑ p∈P,(D p)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact (hY p (Finset.mem_filter.mp hp).2).trans_eq (by unfold D; ring)
    unfold prattLabelDepthMean
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hQ) (by positivity)).trans (hSq.trans ?_)
    unfold C
    nlinarith only [mul_nonneg (show 0≤4*B^2*Real.log 2 by positivity) (show 0≤u-1 by linarith)]
  have hCrr := HL Y hY u
  have hNow := HK z w hz hw g h hg hh
  let M := prattLabelDepthMean Y u
  let T := prattLabelDepthPrimitive Y u
  let D := prattLabelComplexModelCorrection Y u
  let O := prattLabelComplexOffDiagonalModel ⌊Real.exp u⌋₊ G F
  let b := z*star w
  change ‖M-b*(prattLabelComplexFullModel u G F/(u:ℂ))‖≤K*u^d at hNow
  have hModel : prattLabelComplexFullModel u G F=M+T+D+O := by
    unfold prattLabelComplexFullModel prattLabelComplexDiagonalModel
    change prattLabelDepthModel Y u+O=M+T+D+O
    rw [pratt_label_depth_model_primitive_exact Y u hU.le]
  have he : M-b*((T+O)/(u:ℂ))=
      (M-b*(prattLabelComplexFullModel u G F/(u:ℂ)))+b*((M+D)/(u:ℂ)) := by
    rw [hModel]
    ring
  have hb : ‖b‖≤1 := by
    unfold b
    rw [norm_mul,norm_star]
    exact (mul_le_mul hz hw (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hE : ‖b*((M+D)/(u:ℂ))‖≤C+L := by
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU.le]
    have HH : ‖M+D‖≤C*u+L := (norm_add_le _ _).trans (add_le_add hR hCrr)
    refine (mul_le_mul hb (div_le_div_of_nonneg_right HH hU.le) (by positivity) (by norm_num)).trans ?_
    rw [one_mul,add_div,show C*u/u=C by field_simp [hU.ne']
    ]
    exact add_le_add_left (div_le_self hL.le hu) C
  change ‖M-b*((T+O)/(u:ℂ))‖≤_
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hNow hE).trans ?_)
  have hP : 1≤u^d := Real.one_le_rpow hu hd₀
  have hh := le_mul_of_one_le_right (add_nonneg hC hL.le) hP
  nlinarith only [hh]

#print axioms pratt_labels_depth_mixed_renewal
end
end Pratt
