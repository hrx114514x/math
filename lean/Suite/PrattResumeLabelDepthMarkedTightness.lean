import Suite.PrattResumeLabelDepthActualRootVariance
import Suite.PrattResumeLabelDepthActualRootMean
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1450000

def prattLabelActualDepthEmpiricalCenter (u : ℝ) : ℝ :=
  (∑ p∈prattLabelExpPrimeCut u,prattLabelCenteredDepth p)/((prattLabelExpPrimeCut u).card:ℝ)

def prattLabelActualDepthEmpiricalVariance (u : ℝ) : ℝ :=
  prattLabelDepthMeanSquare
    (fun p=>prattLabelCenteredDepth p-prattLabelActualDepthEmpiricalCenter u) u

theorem pratt_labels_depth_marked_second_moment_tight (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) (hc : 0<∑' q,c q) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      prattLabelDepthMeanSquare (prattLabelNormalizedPathLength (∑' q,c q)) u≤K ∧
      ∀ t : ℝ,0<t→
        (((prattLabelExpPrimeCut u).filter
            (fun p=>t < |prattLabelNormalizedPathLength (∑' q,c q) p|)).card:ℝ)/
            ((prattLabelExpPrimeCut u).card:ℝ)≤K/t^2 := by
  obtain ⟨β,hβ⟩:=pratt_labels_depth_root_mean_limit H
  have hM : Tendsto prattLabelActualDepthEmpiricalCenter atTop (𝓝 β) :=
    hβ.comp Real.tendsto_exp_atTop
  let v := 2-Real.pi^2/6
  have hVar : Tendsto prattLabelActualDepthEmpiricalVariance atTop (𝓝 v) :=
    (pratt_labels_depth_root_variance_limit H).comp Real.tendsto_exp_atTop
  let d := ∑' q,c q
  let W := prattLabelNormalizedPathLength d
  let M := |β|+1
  let K := 2+4*((|v|+1)+M^2)
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  have hM' := hM.eventually (Metric.ball_mem_nhds β (by norm_num : (0:ℝ)<1))
  have hV' := hVar.eventually (Metric.ball_mem_nhds v (by norm_num : (0:ℝ)<1))
  have hE := (pratt_labels_depth_true_centering_l2 H c hTc hc).eventually
    (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hM',hV',hE,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)]
    with u hMu hVu hEu hN hu
  let P := prattLabelExpPrimeCut u
  let m := prattLabelActualDepthEmpiricalCenter u
  have hm : |m|≤M := by
    have H₁ : |m-β|<1 := by simpa only [Metric.mem_ball,Real.dist_eq] using hMu
    have he := abs_sub_le m β 0
    rw [sub_zero,sub_zero] at he
    unfold M
    linarith
  have hv : prattLabelActualDepthEmpiricalVariance u≤|v|+1 := by
    have h : |prattLabelActualDepthEmpiricalVariance u-v|<1 := by
      simpa only [Metric.mem_ball,Real.dist_eq] using hVu
    linarith only [(abs_lt.mp h).2,le_abs_self v]
  have hu₀ : 0<u := by linarith
  have hN₀ : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
  have hD : prattLabelDepthMeanSquare prattLabelCenteredDepth u≤2*((|v|+1)+M^2) := by
    have H := pratt_label_depth_mean_square_add_le u (fun p=>prattLabelCenteredDepth p-m) (fun _=>m)
    have hMe : prattLabelDepthMeanSquare (fun _=>m) u=m^2 := by
      unfold prattLabelDepthMeanSquare
      rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hN₀.ne']
    rw [hMe] at H
    simp only [sub_add_cancel] at H
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add hv
      ((sq_abs m).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hm 2))) (by norm_num))
  have hW : prattLabelDepthMeanSquare W u≤K := by
    have he : prattLabelDepthMeanSquare (fun p=>W p-prattLabelCenteredDepth p) u≤1 := hEu.le
    have H := pratt_label_depth_mean_square_add_le u (fun p=>W p-prattLabelCenteredDepth p)
      prattLabelCenteredDepth
    simp only [sub_add_cancel] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (add_le_add he hD) (by norm_num)).trans_eq (by unfold K; ring))
  refine ⟨hW,?_⟩
  intro t ht
  let S := P.filter (fun p=>t < |W p|)
  change (S.card:ℝ)/(P.card:ℝ)≤K/t^2
  have hSe : (S.card:ℝ)*t^2≤∑ p∈P,(W p)^2 := by
    rw [←show ∑ _p∈S,t^2=(S.card:ℝ)*t^2 by rw [Finset.sum_const,nsmul_eq_mul]]
    refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _=>sq_nonneg _))
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact (pow_le_pow_left₀ ht.le h.le 2).trans_eq (sq_abs _)
  apply (le_div_iff₀ (by positivity : 0<t^2)).mpr
  have h := div_le_div_of_nonneg_right hSe hN₀.le
  rw [mul_comm, mul_div_assoc, mul_comm] at h
  exact h.trans hW

#print axioms pratt_labels_depth_marked_second_moment_tight
end
end Pratt
