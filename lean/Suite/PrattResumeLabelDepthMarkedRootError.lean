import Suite.PrattResumeLabelDepthChildMassDefect
import Suite.PrattResumeLabelDepthRootModelNormalization
import Suite.PrattResumeLabelDepthLogLogTransfer
import Suite.PrattResumeLabelDepthMarginalRate
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_label_depth_mean_absolute_le_square (u : ℝ) (F : ℕ→ℝ)
    (hN : 0<((prattLabelExpPrimeCut u).card:ℝ)) :
    prattLabelDepthAvg u (fun p=>|F p|)≤Real.sqrt (prattLabelDepthMeanSquare F u) := by
  have h := pratt_label_depth_avg_mul_le u (fun p=>|F p|) (fun _=>1) hN (fun _ _=>abs_nonneg _)
    (fun _ _=>zero_le_one)
  have he : prattLabelDepthAvg u (fun _=> (1:ℝ)^2)=1 := by
    unfold prattLabelDepthAvg
    rw [Finset.sum_const,nsmul_eq_mul,one_pow,mul_one,div_self hN.ne']
  rw [he,mul_one] at h
  simpa only [mul_one,sq_abs,prattLabelDepthAvg,prattLabelDepthMeanSquare] using h

theorem pratt_labels_depth_loglog_replacement_l1 (H : PrattLabelsExternalH) :
    Tendsto (fun u : ℝ=>prattLabelDepthAvg u (fun p=>|Real.log (Real.log (p:ℝ))-Real.log u|))
      atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (pratt_labels_depth_loglog_replacement_l2 H)
  rw [Real.sqrt_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _=>by unfold prattLabelDepthAvg; positivity)) ?_
  filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u hN hu
  have hu₀ : 0<u := by linarith
  have hN₀ : 0<((prattLabelExpPrimeCut u).card:ℝ) :=
    (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
  exact pratt_label_depth_mean_absolute_le_square u _ hN₀

theorem pratt_labels_depth_log_ratio_defect_vanishes (H : PrattLabelsExternalH) :
    Tendsto (fun u : ℝ=>prattLabelDepthAvg u (prattLabelDepthLogRatioDefect u)) atTop (𝓝 0) := by
  have hd : Tendsto (fun u : ℝ=>8*u^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).const_mul (8:ℝ)
  have hLog := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have hu₀ : 0<u := by linarith
    unfold prattLabelDepthAvg
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨hm,hp'⟩:=Finset.mem_filter.mp hp
    have hpU := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hm).2
    have hlU := (Real.log_le_log (by exact_mod_cast hp'.pos) hpU).trans_eq (Real.log_exp u)
    exact sub_nonneg.mpr ((div_le_iff₀ hu₀).mpr (by simpa only [one_mul] using hlU))
  · filter_upwards [pratt_labels_depth_prime_log_ratio_defect H,hLog,eventually_ge_atTop (1:ℝ)] with u hQ hlog hu
    have hu₀ : 0<u := by linarith
    have ht := Real.log_nonneg hu
    have he : Real.log u≤u^(1/2:ℝ) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (Real.rpow_nonneg hu₀.le _),one_mul] using hlog
    have hv : 1≤u^(1/2:ℝ) := Real.one_le_rpow hu (by norm_num)
    refine hQ.trans ((div_le_div_of_nonneg_right
      (show 2*Real.log u+6≤8*u^(1/2:ℝ) by linarith) hu₀.le).trans_eq ?_)
    have H := Real.rpow_sub hu₀ (1/2) 1
    rw [Real.rpow_one] at H
    rw [mul_div_assoc,←H]
    congr 1
    norm_num

theorem pratt_labels_depth_marked_root_error_l1 (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) (hc : 0<∑' q,c q) :
    Tendsto (fun u : ℝ=>prattLabelDepthAvg u (fun p=>
      |prattLabelNormalizedPathLength (∑' q,c q) p-
        (1+(∑ q∈children p,prattLabelChildMass u q*prattLabelNormalizedPathLength (∑' q,c q) q)+
          (∑ q∈children p,prattLabelChildMass u q*Real.log (prattLabelChildMass u q)))|))
      atTop (𝓝 0) := by
  let d := ∑' q,c q
  let B := (2/Real.log 2:ℝ)
  have hB : 0<B := by unfold B; positivity
  have hd : 0<d := hc
  let L (u : ℝ) (p : ℕ) := |(prattLabelDepthPathLength p:ℝ)/Real.log (p:ℝ)-(prattLabelDepthPathLength p:ℝ)/u|
  let E (u : ℝ) (p : ℕ) := |Real.log (Real.log (p:ℝ))-Real.log u|
  let R (u : ℝ) (p : ℕ) := |(1-(∑ q∈children p,prattLabelChildMass u q))*Real.log u|
  let D (p : ℕ) := |(vertices p:ℝ)/Real.log (p:ℝ)-d|
  let f := prattLabelDepthLogRatioDefect
  obtain ⟨J,hJ,HJ⟩ := pratt_labels_depth_marginal_rate H c hTc (fun _=>1) (by intros; norm_num)
  have hD : Tendsto (fun u=>prattLabelDepthAvg u D) atTop (𝓝 0) := by
    have hT : Tendsto (fun u : ℝ=>J*u^(-(2/5:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).const_mul J
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall (fun _=>by unfold prattLabelDepthAvg; positivity)) ?_
    filter_upwards [Real.tendsto_exp_atTop.eventually HJ] with u hu
    have he (p : ℕ) : labelCost (fun _=>1) p=(vertices p:ℝ) := by
      rw [←pratt_down_words_label_sum,←pratt_down_words_card]
      simp
    simpa only [D,d,prattLabelDepthAvg,prattLabelExpPrimeCut,he,one_mul,Real.log_exp] using hu
  have hL := pratt_labels_depth_path_length_replace_log_l1 H
  have hE := pratt_labels_depth_loglog_replacement_l1 H
  have hR := pratt_labels_depth_child_mass_defect_l1 H
  have hF := pratt_labels_depth_log_ratio_defect_vanishes H
  have hInv : Tendsto (fun u : ℝ=>1/u) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hSum := (((((hL.const_mul (1/d)).add hE).add hR).add (hD.const_mul (1/d))).add
    (hF.const_mul (B/d))).add (hInv.const_mul (1/d))
  simp only [mul_zero,add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall (fun _=>by unfold prattLabelDepthAvg; positivity)) ?_
  filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u hN hu
  let P := prattLabelExpPrimeCut u
  let T := Real.log u
  have hu₀ : 0<u := by linarith
  have hN₀ : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
  have hPt (p : ℕ) (hp : p∈P) :
      |prattLabelNormalizedPathLength d p-
        (1+(∑ q∈children p,prattLabelChildMass u q*prattLabelNormalizedPathLength d q)+
          (∑ q∈children p,prattLabelChildMass u q*Real.log (prattLabelChildMass u q)))|≤
      (1/d)*L u p+E u p+R u p+(1/d)*D p+(B/d)*f u p+(1/d)*(1/u) := by
    obtain ⟨hm,hp'⟩:=Finset.mem_filter.mp hp
    have hl : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp'.one_lt)
    have hpU := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hm).2
    have hlU := (Real.log_le_log (by exact_mod_cast hp'.pos) hpU).trans_eq (Real.log_exp u)
    have hF₀ : 0≤f u p := sub_nonneg.mpr ((div_le_iff₀ hu₀).mpr (by simpa only [one_mul] using hlU))
    have hV : (vertices p:ℝ)/Real.log (p:ℝ)≤B :=
      (div_le_iff₀ hl).mpr (pratt_label_vertices_log_upper p hp')
    have hVertex : |((vertices p:ℝ)-1)/(d*u)-1|≤(1/d)*D p+(B/d)*f u p+(1/d)*(1/u) := by
      have he : ((vertices p:ℝ)-1)/(d*u)-1 =
          (1/d)*((vertices p:ℝ)/Real.log (p:ℝ)-d)-
            (1/d)*(((vertices p:ℝ)/Real.log (p:ℝ))*f u p)-(1/d)*(1/u) := by
        unfold f prattLabelDepthLogRatioDefect
        field_simp [hd.ne',hu₀.ne',hl.ne'] <;> ring
      rw [he]
      refine (abs_sub _ _).trans ((add_le_add_right (abs_sub _ _) _).trans ?_)
      rw [abs_mul (1/d),abs_mul (1/d),abs_of_nonneg (one_div_nonneg.mpr hd.le),
        abs_of_nonneg (by positivity : 0≤((vertices p:ℝ)/Real.log (p:ℝ))*f u p),
        abs_of_nonneg (by positivity : 0≤(1/d)*(1/u))]
      unfold D
      exact add_le_add_right (add_le_add_left
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV hF₀) (by positivity)).trans_eq (by ring)) _) _
    have hrec : (prattLabelDepthPathLength p:ℝ)/(d*u)-T=
        ((vertices p:ℝ)-1)/(d*u)+
        (∑ q∈children p,prattLabelChildMass u q*prattLabelNormalizedPathLength d q)+
        (∑ q∈children p,prattLabelChildMass u q*Real.log (prattLabelChildMass u q))+
        ((∑ q∈children p,prattLabelChildMass u q)-1)*T := by
      by_cases h₂ : p=2
      · subst p
        have hCh : children 2=∅ := by simp [children]
        rw [prattLabelDepthPathLength,prattDownWords,if_pos (by decide),vertices,if_pos (by decide),hCh]
        simp
      · exact pratt_label_depth_marked_actual_root_recursion p (lt_of_le_of_ne hp'.two_le (Ne.symm h₂)) d u hd hu₀
    let Z := (∑ q∈children p,prattLabelChildMass u q*prattLabelNormalizedPathLength d q)
      +(∑ q∈children p,prattLabelChildMass u q*Real.log (prattLabelChildMass u q))
    rw [show 1+(∑ q∈children p,prattLabelChildMass u q*prattLabelNormalizedPathLength d q)+
      (∑ q∈children p,prattLabelChildMass u q*Real.log (prattLabelChildMass u q))=1+Z by unfold Z; ring]
    have he : prattLabelNormalizedPathLength d p-(1+Z)=
        (1/d)*((prattLabelDepthPathLength p:ℝ)/Real.log (p:ℝ)-(prattLabelDepthPathLength p:ℝ)/u)-
        (Real.log (Real.log (p:ℝ))-T)-
        (1-(∑ q∈children p,prattLabelChildMass u q))*T+
        (((vertices p:ℝ)-1)/(d*u)-1) := by
      unfold prattLabelNormalizedPathLength Z
      rw [show (prattLabelDepthPathLength p:ℝ)/(d*Real.log (p:ℝ))=
        (1/d)*((prattLabelDepthPathLength p:ℝ)/Real.log (p:ℝ)) by ring,
        mul_sub,show (1/d)*((prattLabelDepthPathLength p:ℝ)/u)=(prattLabelDepthPathLength p:ℝ)/(d*u) by ring]
      linarith only [hrec]
    let a := (1/d)*((prattLabelDepthPathLength p:ℝ)/Real.log (p:ℝ)-(prattLabelDepthPathLength p:ℝ)/u)
    let b := Real.log (Real.log (p:ℝ))-T
    let r := (1-(∑ q∈children p,prattLabelChildMass u q))*T
    rw [he]
    change |a-b-r+(((vertices p:ℝ)-1)/(d*u)-1)|≤_
    have hPart := (abs_sub (a-b) r).trans (add_le_add_right (abs_sub a b) _)
    have H := (abs_add_le (a-b-r) (((vertices p:ℝ)-1)/(d*u)-1)).trans (add_le_add hPart hVertex)
    dsimp only [a,b,r] at H
    rw [abs_mul (1/d),abs_of_nonneg (one_div_nonneg.mpr hd.le)] at H
    exact H.trans_eq (by unfold L E R; ring)
  unfold prattLabelDepthAvg
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hPt) hN₀.le).trans_eq ?_
  simp_rw [Finset.sum_add_distrib]
  rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  simp only [add_div,mul_div_assoc,prattLabelDepthAvg]
  have he : (P.card:ℝ)*(1/d*(1/u/(P.card:ℝ)))=1/d*(1/u) := by
    field_simp [hN₀.ne',hd.ne',hu₀.ne'] <;> ring
  rw [he]

#print axioms pratt_labels_depth_marked_root_error_l1
end
end Pratt
