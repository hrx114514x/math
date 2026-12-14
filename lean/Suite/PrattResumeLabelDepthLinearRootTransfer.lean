import Suite.PrattResumeLabelDepthScalarTransfer
import Suite.PrattResumeLabelDepthLogLogTransfer
import Suite.PrattResumeLabelDepthDifferenceGlobal
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1400000

def prattLabelDepthLinearRoot (T : ℝ) (p : ℕ) : ℝ :=
  ((prattLabelTotalDepth p:ℝ)-T*(vertices p:ℝ))/Real.log (p:ℝ)

def prattLabelDepthMeanSquare (f : ℕ→ℝ) (u : ℝ) : ℝ :=
  (∑ p∈prattLabelExpPrimeCut u,(f p)^2)/((prattLabelExpPrimeCut u).card:ℝ)

theorem pratt_label_depth_mean_square_mono (u : ℝ) (f g : ℕ→ℝ)
    (h : ∀ p∈prattLabelExpPrimeCut u, (f p)^2≤(g p)^2) :
    prattLabelDepthMeanSquare f u≤prattLabelDepthMeanSquare g u :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

theorem pratt_label_depth_mean_square_add_le (u : ℝ) (f g : ℕ→ℝ) :
    prattLabelDepthMeanSquare (fun p=>f p+g p) u≤
      2*(prattLabelDepthMeanSquare f u+prattLabelDepthMeanSquare g u) := by
  unfold prattLabelDepthMeanSquare
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum
    (fun p _=>show (f p+g p)^2≤(2:ℝ)*(f p^2+g p^2) by nlinarith only [sq_nonneg (f p-g p)]))
    (by positivity)).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,mul_div_assoc,add_div]

theorem pratt_label_depth_linear_root_centering_l2 (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) :
    Tendsto (fun u : ℝ=>prattLabelDepthMeanSquare
      (fun p=>prattLabelDepthLinearRoot (Real.log u) p/(∑' q,c q)-prattLabelCenteredDepth p) u)
      atTop (𝓝 0) := by
  let d := ∑' q,c q
  let B := (2/Real.log 2:ℝ)
  let J := (B+d)/d^2
  let s (p : ℕ) := (vertices p:ℝ)/Real.log (p:ℝ)-d
  have hd : 0<d := hc
  have hB : 0<B := by unfold B; positivity
  have hJ : 0≤J := by unfold J; positivity
  obtain ⟨M,hM,HM⟩ := pratt_labels_depth_marginal_rate H c hTc (fun _=>1) (by intros; norm_num)
  have hLog := (isLittleO_log_rpow_atTop (r:=1/10) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  have hS : Tendsto (fun u : ℝ=>prattLabelDepthMeanSquare (fun p=>-(Real.log u)*(s p/d)) u)
      atTop (𝓝 0) := by
    have hE : Tendsto (fun u : ℝ=>J*M*u^(-(1/5:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : 0<(1/5:ℝ))).const_mul (J*M)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (Eventually.of_forall fun u=>by unfold prattLabelDepthMeanSquare; positivity) ?_
    filter_upwards [hLog,Real.tendsto_exp_atTop.eventually HM,eventually_ge_atTop (1:ℝ)] with u hlog HM hu
    let P := prattLabelExpPrimeCut u
    have hu₀ : 0<u := by linarith
    have hg : 0≤Real.log u := Real.log_nonneg hu
    have hlog' : Real.log u≤u^(1/10:ℝ) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hg,abs_of_nonneg (Real.rpow_nonneg hu₀.le _),one_mul] using hlog
    have hPow : (Real.log u)^2≤u^(1/5:ℝ) := by
      refine (pow_le_pow_left₀ hg hlog' 2).trans_eq ?_
      rw [←Real.rpow_natCast (u^(1/10:ℝ)) 2,←Real.rpow_mul hu₀.le]
      congr 1
      norm_num
    have HM' : (∑ p∈P,|s p|)/(P.card:ℝ)≤M*u^(-(2/5:ℝ)) := by
      have he (p : ℕ) : labelCost (fun _=>1) p=(vertices p:ℝ) := by
        rw [←pratt_down_words_label_sum,←pratt_down_words_card]
        simp
      simpa only [s,d,P,prattLabelExpPrimeCut,he,one_mul,Real.log_exp] using HM
    have hPt (p : ℕ) (hp : p∈P) :
        (-(Real.log u)*(s p/d))^2≤((Real.log u)^2*J)*|s p| := by
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      have hl : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp'.one_lt)
      have hv : (vertices p:ℝ)/Real.log (p:ℝ)≤B :=
        (div_le_iff₀ hl).mpr (pratt_label_vertices_log_upper p hp')
      have hD : |s p|≤B+d := by
        unfold s
        exact abs_le.mpr ⟨by linarith [show 0≤(vertices p:ℝ)/Real.log (p:ℝ) by positivity],by linarith⟩
      have h := mul_le_mul_of_nonneg_right hD (abs_nonneg (s p))
      rw [show (B+d)*|s p|=|s p| *(B+d) by ring] at h
      have hSq : (s p)^2≤(B+d)*|s p| := by nlinarith only [h,sq_abs (s p)]
      rw [mul_pow,neg_sq,div_pow]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSq (sq_nonneg d)) (sq_nonneg _)).trans_eq ?_
      unfold J
      ring
    unfold prattLabelDepthMeanSquare
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hPt) (by positivity)).trans ?_
    rw [←Finset.mul_sum,mul_div_assoc]
    have hZ := mul_le_mul hPow HM' (by positivity) (by positivity : 0≤u^(1/5:ℝ))
    rw [show (Real.log u)^2*J*((∑ p∈P,|s p|)/(P.card:ℝ))=
      J*((Real.log u)^2*((∑ p∈P,|s p|)/(P.card:ℝ))) by ring]
    exact (mul_le_mul_of_nonneg_left hZ hJ).trans_eq (by
      rw [show u^(1/5:ℝ)*(M*u^(-(2/5:ℝ)))=M*u^(-(1/5:ℝ)) by
        rw [show u^(1/5:ℝ)*(M*u^(-(2/5:ℝ)))=M*(u^(1/5:ℝ)*u^(-(2/5:ℝ))) by ring,
          ←Real.rpow_add hu₀]
        congr 2
        norm_num]
      ring)
  let f (u : ℝ) (p : ℕ) := Real.log (Real.log (p:ℝ))-Real.log u
  let g (p : ℕ) := prattLabelNormalizedPathLength d p-prattLabelCenteredDepth p
  have hf : Tendsto (fun u=>prattLabelDepthMeanSquare (f u) u) atTop (𝓝 0) :=
    pratt_labels_depth_loglog_replacement_l2 H
  have hg : Tendsto (fun u=>prattLabelDepthMeanSquare g u) atTop (𝓝 0) :=
    pratt_labels_depth_true_centering_l2 H c hTc hc
  have hT := ((hf.add hS).const_mul (2:ℝ)).add hg
  have hT' := hT.const_mul (2:ℝ)
  simp only [add_zero,mul_zero] at hT'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT'
    (Eventually.of_forall fun u=>by unfold prattLabelDepthMeanSquare; positivity) ?_
  filter_upwards [] with u
  let k (p : ℕ) := -(Real.log u)*(s p/d)
  have he (p : ℕ) : prattLabelDepthLinearRoot (Real.log u) p/d-prattLabelCenteredDepth p=
      (f u p+k p)+g p := by
    unfold prattLabelDepthLinearRoot f k s g prattLabelNormalizedPathLength
    change ((prattLabelTotalDepth p:ℝ)-Real.log u*(vertices p:ℝ))/Real.log (p:ℝ)/d-
        prattLabelCenteredDepth p=
      (Real.log (Real.log (p:ℝ))-Real.log u+(-Real.log u)*
        (((vertices p:ℝ)/Real.log (p:ℝ)-d)/d))+
        ((prattLabelTotalDepth p:ℝ)/(d*Real.log (p:ℝ))-Real.log (Real.log (p:ℝ))-
          prattLabelCenteredDepth p)
    simp only [div_eq_mul_inv,mul_inv_rev]
    generalize (Real.log (p:ℝ))⁻¹=x
    field_simp [hd.ne'] <;> ring
  change prattLabelDepthMeanSquare
    (fun p=>prattLabelDepthLinearRoot (Real.log u) p/d-prattLabelCenteredDepth p) u≤_
  simp_rw [he]
  exact (pratt_label_depth_mean_square_add_le u (fun p=>f u p+k p) g).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (pratt_label_depth_mean_square_add_le u (f u) k) _) (by norm_num))

#print axioms pratt_label_depth_linear_root_centering_l2
end
end Pratt
