import Suite.PrattResumeLabelDepthHeightMoments
import Suite.PrattResumeLabelDepthActualMeanIdentity
import Suite.PrattResumeLabelDepthMarginalRate
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

def prattLabelNormalizedPathLength (c : ℝ) (p : ℕ) : ℝ :=
  (prattLabelDepthPathLength p:ℝ)/(c*Real.log (p:ℝ))-Real.log (Real.log (p:ℝ))

theorem pratt_label_average_depth_le_height (p : ℕ) (hp : p.Prime) : prattLabelAverageDepth p≤height p := by
  unfold prattLabelAverageDepth
  have hn : 0<vertices p := by
    rw [←pratt_down_words_card]
    exact Finset.card_pos.mpr ⟨[],(pratt_down_words_mem p []).mpr (by trivial)⟩
  have h : 0<(vertices p:ℝ) := by exact_mod_cast hn
  refine (div_le_iff₀ h).mpr ?_
  have H := Finset.sum_le_sum (s:=prattDownWords p) fun w hw=>
    pratt_label_word_length_le_height hp w hw
  rw [Finset.sum_const,nsmul_eq_mul,pratt_down_words_card,mul_comm] at H
  unfold prattLabelDepthPathLength
  exact_mod_cast H

private theorem pratt_label_depth_moment_envelope_power :
    ∀ᶠ u : ℝ in atTop, (1+Real.log u*Real.log (2+Real.log u))^4 ≤ 81*(u^(1/10:ℝ)) := by
  have hL := (isLittleO_log_rpow_atTop (r:=1/80) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [hL,eventually_ge_atTop (1:ℝ)] with u hL hu
  have hu₀ : 0<u := by linarith
  have ht : 0≤Real.log u := Real.log_nonneg hu
  let v := u^(1/80:ℝ)
  have hv : 1≤v := Real.one_le_rpow hu (by norm_num)
  have hv₀ : 0≤u^(1/80:ℝ) := by positivity
  have hT : Real.log u≤v := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg hv₀,one_mul,v] using hL
  have hl : Real.log (2+Real.log u) ≤ 2+Real.log u-1 := Real.log_le_sub_one_of_pos (by positivity)
  have hM := mul_le_mul hT (show Real.log (2+Real.log u)≤v+1 by linarith) (Real.log_nonneg (by linarith))
    (by linarith : 0≤v)
  have hBase : 1+Real.log u*Real.log (2+Real.log u)≤3*v^2 := by
    nlinarith only [hM,hv,mul_nonneg (show 0≤v-1 by linarith) (show 0≤2*v+1 by linarith)]
  have hh := pow_le_pow_left₀ (by linarith [mul_nonneg ht (Real.log_nonneg (show 1≤2+Real.log u by linarith))] : 0≤1+Real.log u*Real.log (2+Real.log u)) hBase 4
  refine hh.trans_eq ?_
  calc
    (3*v^2)^4=81*v^8 := by ring
    _=81*u^(1/10:ℝ) := by
      rw [show v^8=u^(1/10:ℝ) by
        change (u^(1/80:ℝ))^8=_
        rw [←Real.rpow_natCast (u^(1/80:ℝ)) 8,←Real.rpow_mul hu₀.le]
        congr 1
        norm_num]

theorem pratt_labels_depth_true_centering_l2 (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) :
    Tendsto (fun u : ℝ =>
      (∑ p∈prattLabelExpPrimeCut u,
        (prattLabelNormalizedPathLength (∑' q,c q) p-prattLabelCenteredDepth p)^2)/
        ((prattLabelExpPrimeCut u).card:ℝ)) atTop (𝓝 0) := by
  let d := ∑' q,c q
  let B := 2/Real.log 2
  let W := (B+d)/d
  have hB : 0<B := by unfold B; positivity
  have hd : 0<d := hc
  have hW : 0<W := by unfold W; positivity
  obtain ⟨A,hA,HA⟩ := pratt_labels_depth_height_moments H 4
  obtain ⟨M,hM,HM⟩ := pratt_labels_depth_marginal_rate H c hTc (fun _=>1) (by intros; norm_num)
  have hDecay : Tendsto (fun u : ℝ=> (W/d*M+81*A*W^2)*u^(-(1/10:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).const_mul
      (W/d*M+81*A*W^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDecay
    (Eventually.of_forall (fun u=>by positivity)) ?_
  filter_upwards [HA,Real.tendsto_exp_atTop.eventually HM,pratt_label_depth_moment_envelope_power,
    pratt_labels_prime_count_real_lower H,eventually_ge_atTop (4:ℝ)] with u HA HM HE HN hu
  let P := prattLabelExpPrimeCut u
  let V := u^(1/10:ℝ)
  let Δ (p : ℕ) := |(vertices p:ℝ)/Real.log (p:ℝ)-d|
  have hu₀ : 0<u := by linarith
  have hV : 0<V := by unfold V; positivity
  have hn : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le HN
  have hL : (∑ p∈P,Δ p)/(P.card:ℝ)≤M*u^(-(2/5:ℝ)) := by
    rw [Real.log_exp] at HM
    have he (p : ℕ) : labelCost (fun _=>1) p=(vertices p:ℝ) := by
      rw [←pratt_down_words_label_sum,←pratt_down_words_card]
      simp
    simpa only [P,Δ,prattLabelExpPrimeCut,he,one_mul] using HM
  have hH : (∑ p∈P,(height p:ℝ)^4)/(P.card:ℝ)≤81*A*V :=
    HA.trans ((mul_le_mul_of_nonneg_left HE hA.le).trans_eq (by unfold V; ring))
  have hPt (p : ℕ) (hp : p∈P) :
      (prattLabelNormalizedPathLength d p-prattLabelCenteredDepth p)^2≤
        (W/d*V^2)*Δ p+(W^2/V^2)*(height p:ℝ)^4 := by
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hpL : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp'.one_lt)
    have hN : 0<(vertices p:ℝ) := by
      rw [←pratt_down_words_card]
      exact_mod_cast Finset.card_pos.mpr ⟨[],(pratt_down_words_mem p []).mpr (by trivial)⟩
    have hΔ : Δ p≤B+d := by
      have hVtx : (vertices p:ℝ)/Real.log (p:ℝ)≤B :=
        (div_le_iff₀ hpL).mpr (pratt_label_vertices_log_upper p hp')
      exact abs_le.mpr ⟨by linarith [show 0≤(vertices p:ℝ)/Real.log (p:ℝ) by positivity],by linarith⟩
    have he : |prattLabelNormalizedPathLength d p-prattLabelCenteredDepth p|=
        prattLabelAverageDepth p*(Δ p/d) := by
      rw [show prattLabelNormalizedPathLength d p-prattLabelCenteredDepth p=
          prattLabelAverageDepth p*(((vertices p:ℝ)/Real.log (p:ℝ)-d)/d) by
        unfold prattLabelNormalizedPathLength prattLabelCenteredDepth prattLabelAverageDepth
        field_simp [hpL.ne',hd.ne',hN.ne'] <;> ring]
      rw [abs_mul,abs_div,abs_of_pos hd,abs_of_nonneg
        (by unfold prattLabelAverageDepth; positivity : 0≤prattLabelAverageDepth p)]
    have hfactor : 0≤Δ p/d := by unfold Δ; positivity
    have hfactor' : Δ p/d≤W := div_le_div_of_nonneg_right hΔ hd.le
    rw [←sq_abs,he]
    by_cases hs : (height p:ℝ)≤V
    · have hD : prattLabelAverageDepth p*(Δ p/d)≤V*(Δ p/d) :=
        mul_le_mul_of_nonneg_right ((pratt_label_average_depth_le_height p hp').trans hs) hfactor
      refine (pow_le_pow_left₀ (by unfold prattLabelAverageDepth; positivity) hD 2).trans ?_
      have hSq := mul_le_mul_of_nonneg_right hfactor' hfactor
      have hPoint : (V*(Δ p/d))^2≤(W/d*V^2)*Δ p := by
        calc
          _ = ((Δ p/d)*(Δ p/d))*V^2 := by ring
          _ ≤ (W*(Δ p/d))*V^2 := mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
          _ = _ := by ring
      exact hPoint.trans (le_add_of_nonneg_right (by positivity))
    · have hh : V≤(height p:ℝ) := (lt_of_not_ge hs).le
      have hD : prattLabelAverageDepth p*(Δ p/d)≤(height p:ℝ)*W :=
        mul_le_mul (pratt_label_average_depth_le_height p hp') hfactor' hfactor (by positivity)
      refine (pow_le_pow_left₀ (by unfold prattLabelAverageDepth; positivity) hD 2).trans ?_
      have hSq := pow_le_pow_left₀ hV.le hh 2
      have hPow : ((height p:ℝ)*W)^2≤(W^2/V^2)*(height p:ℝ)^4 := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (by positivity : 0<V^2)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hSq (show 0≤(height p:ℝ)^2*W^2 by positivity)]
      exact hPow.trans (le_add_of_nonneg_left (by unfold Δ; positivity))
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hPt) hn.le).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,add_div,mul_div_assoc,mul_div_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_left hL (by positivity))
    (mul_le_mul_of_nonneg_left hH (by positivity))).trans ?_
  have hv₂ : V^2=u^(1/5:ℝ) := by
    change (u^(1/10:ℝ))^2=_
    rw [←Real.rpow_natCast (u^(1/10:ℝ)) 2,←Real.rpow_mul hu₀.le]
    congr 1
    norm_num
  have hv₃ : V^2*u^(-(2/5:ℝ))≤u^(-(1/10:ℝ)) := by
    rw [hv₂,←Real.rpow_add hu₀]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num
  have hv₄ : (W^2/V^2)*(81*A*V)=81*A*W^2*u^(-(1/10:ℝ)) := by
    rw [Real.rpow_neg hu₀.le]
    change _=81*A*W^2*V⁻¹
    field_simp [hV.ne']
    <;> ring
  rw [hv₄,add_mul]
  apply add_le_add_right
  convert mul_le_mul_of_nonneg_left hv₃ (show 0≤W/d*M by positivity) using 1 <;> ring

#print axioms pratt_label_average_depth_le_height
#print axioms pratt_labels_depth_true_centering_l2
end
end Pratt
