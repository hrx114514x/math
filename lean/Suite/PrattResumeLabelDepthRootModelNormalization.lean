import Suite.PrattResumeLabelDepthHeightMomentEnvelope
import Suite.PrattResumeLabelDepthLinearRootTransfer
import Suite.PrattResumeLabelDepthPrimeNormReplace
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1750000

def prattLabelDepthAvg (u : ℝ) (F : ℕ→ℝ) : ℝ :=
  (∑ p∈prattLabelExpPrimeCut u,F p)/((prattLabelExpPrimeCut u).card:ℝ)

def prattLabelDepthLogRatioDefect (u : ℝ) (p : ℕ) : ℝ := 1-Real.log (p:ℝ)/u

theorem pratt_label_depth_avg_mul_le (u : ℝ) (F G : ℕ→ℝ)
    (hN : 0<((prattLabelExpPrimeCut u).card:ℝ))
    (hF : ∀ p∈prattLabelExpPrimeCut u,0≤F p)
    (hG : ∀ p∈prattLabelExpPrimeCut u,0≤G p) :
    prattLabelDepthAvg u (fun p=>F p*G p)≤
       Real.sqrt (prattLabelDepthAvg u (fun p=>(F p)^2)*
        prattLabelDepthAvg u (fun p=>(G p)^2)) := by
  let P := prattLabelExpPrimeCut u
  let N := (P.card:ℝ)
  let A := ∑ p∈P,(F p)^2
  let B := ∑ p∈P,(G p)^2
  let C := ∑ p∈P,F p*G p
  have hA : 0≤A := by unfold A; positivity
  have hB : 0≤B := by unfold B; positivity
  have hC : 0≤C := Finset.sum_nonneg (fun p hp=>mul_nonneg (hF p hp) (hG p hp))
  have H : C^2≤A*B := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  change C/N≤Real.sqrt ((A/N)*(B/N))
  refine (Real.le_sqrt (div_nonneg hC hN.le) (by positivity)).mpr ?_
  rw [div_pow,show (A/N)*(B/N)=A*B/N^2 by ring]
  exact div_le_div_of_nonneg_right H (sq_nonneg N)

theorem pratt_labels_depth_prime_log_ratio_defect (H : PrattLabelsExternalH) :
    ∀ᶠ u : ℝ in atTop,prattLabelDepthAvg u (prattLabelDepthLogRatioDefect u)≤(2*Real.log u+6)/u := by
  filter_upwards [pratt_label_depth_actual_normalization_replace H 1 (by norm_num),
    eventually_ge_atTop (1:ℝ)] with u HLu hu
  have hu₀ : 0<u := by linarith
  have H₀ := HLu (fun p=>(Real.log (p:ℝ):ℂ)) (fun p hp=>by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)),one_mul])
  rw [one_mul] at H₀
  change (_/_:ℝ)≤_ 
  convert H₀ using 1
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hm,hp'⟩:=Finset.mem_filter.mp hp
  have hℓ : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp'.one_lt)
  have hpU := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hm).2
  have hlU := (Real.log_le_log (by exact_mod_cast hp'.pos) hpU).trans_eq (Real.log_exp u)
  unfold prattLabelDepthLogRatioDefect
  rw [←Complex.ofReal_div,←Complex.ofReal_div,div_self hℓ.ne',←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr ((div_le_iff₀ hu₀).mpr (by simpa only [one_mul] using hlU)))]

theorem pratt_labels_depth_path_length_replace_log_l1 (H : PrattLabelsExternalH) :
    Tendsto (fun u : ℝ=>prattLabelDepthAvg u (fun p=>
      |(prattLabelDepthPathLength p:ℝ)/Real.log (p:ℝ)-(prattLabelDepthPathLength p:ℝ)/u|))
      atTop (𝓝 0) := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_shifted_height_second H
  have hLog := (isLittleO_log_rpow_atTop (r:=1/8) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  have hD : Tendsto (fun u : ℝ=>B*Real.sqrt (8*K)*u^(-(33/80:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<33/80)).const_mul (B*Real.sqrt (8*K))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    (Eventually.of_forall (fun _=>by unfold prattLabelDepthAvg; positivity)) ?_
  filter_upwards [HK,hLog,pratt_labels_depth_prime_log_ratio_defect H,pratt_labels_prime_count_real_lower H,
    eventually_ge_atTop (1:ℝ)] with u hKu hlog hDR hN hu
  let P := prattLabelExpPrimeCut u
  let f := prattLabelDepthLogRatioDefect u
  let h (p : ℕ) := (height p:ℝ)
  have hu₀ : 0<u := by linarith
  have hT : 0≤Real.log u := Real.log_nonneg hu
  have hN₀ : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
  have hP (p : ℕ) (hp : p∈P) :
      p.Prime ∧ 0<Real.log (p:ℝ) ∧ Real.log (p:ℝ)≤u := by
    obtain ⟨hm,hp'⟩:=Finset.mem_filter.mp hp
    have H := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hm).2
    exact ⟨hp',Real.log_pos (by exact_mod_cast hp'.one_lt),
      (Real.log_le_log (by exact_mod_cast hp'.pos) H).trans_eq (Real.log_exp u)⟩
  have hf (p : ℕ) (hp : p∈P) : 0≤f p ∧ f p≤1 := by
    have H := hP p hp
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hu₀).mpr (by simpa only [one_mul] using H.2.2)),
      sub_le_self _ (div_nonneg H.2.1.le hu₀.le)⟩
  have hFa : prattLabelDepthAvg u (fun p=>(f p)^2)≤prattLabelDepthAvg u f := by
    unfold prattLabelDepthAvg
    apply div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) hN₀.le
    intro p hp
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left (hf p hp).2 (hf p hp).1
  have hHp : prattLabelDepthAvg u (fun p=>(h p)^2)≤K*u^(1/20:ℝ) := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=P) (fun p hp=>?_)) hN₀.le).trans hKu
    exact pow_le_pow_left₀ (by positivity : 0≤h p) (le_add_of_nonneg_right hT) 2
  have hLogu : Real.log u≤u^(1/8:ℝ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hT,abs_of_nonneg (Real.rpow_nonneg hu₀.le _),one_mul] using hlog
  have hFexp : prattLabelDepthAvg u (fun p=>(f p)^2)≤8*u^(-(7/8:ℝ)) := by
    refine (hFa.trans hDR).trans ?_
    have hV : 1≤u^(1/8:ℝ) := Real.one_le_rpow hu (by norm_num)
    have H : 2*Real.log u+6≤8*u^(1/8:ℝ) := by linarith
    refine (div_le_div_of_nonneg_right H hu₀.le).trans_eq ?_
    have he := Real.rpow_sub hu₀ (1/8) 1
    rw [Real.rpow_one] at he
    rw [mul_div_assoc,←he]
    congr 1
    norm_num
  have hPt (p : ℕ) (hp : p∈P) :
      |(prattLabelDepthPathLength p:ℝ)/Real.log (p:ℝ)-(prattLabelDepthPathLength p:ℝ)/u|≤B*h p*f p := by
    have ⟨hpr,hL,hU⟩:=hP p hp
    have hN : 0<(vertices p:ℝ) := by
      rw [←pratt_down_words_card]
      exact_mod_cast Finset.card_pos.mpr ⟨[],(pratt_down_words_mem p []).mpr (by trivial)⟩
    have hA := pratt_label_average_depth_le_height p hpr
    have hV : (vertices p:ℝ)/Real.log (p:ℝ)≤B :=
      (div_le_iff₀ hL).mpr (pratt_label_vertices_log_upper p hpr)
    have he :
        (prattLabelDepthPathLength p:ℝ)/Real.log (p:ℝ)-(prattLabelDepthPathLength p:ℝ)/u=
          prattLabelAverageDepth p*((vertices p:ℝ)/Real.log (p:ℝ))*f p := by
      unfold prattLabelAverageDepth f prattLabelDepthLogRatioDefect
      field_simp [hN.ne',hL.ne',hu₀.ne'] <;> ring
    rw [he,abs_of_nonneg (by
      have := (hf p hp).1
      unfold prattLabelAverageDepth
      positivity)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hA hV (by positivity) (by positivity)) (hf p hp).1).trans_eq (by ring)
  unfold prattLabelDepthAvg
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hPt) hN₀.le).trans ?_
  simp_rw [mul_assoc B,←Finset.mul_sum,mul_div_assoc]
  have hc := pratt_label_depth_avg_mul_le u h f hN₀ (fun p _=>by positivity) (fun p hp=>(hf p hp).1)
  refine (mul_le_mul_of_nonneg_left hc hB.le).trans ?_
  have hBound := Real.sqrt_le_sqrt (mul_le_mul hHp hFexp (by unfold prattLabelDepthAvg; positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_left hBound hB.le).trans_eq ?_
  rw [show K*u^(1/20:ℝ)*(8*u^(-(7/8:ℝ)))=(8*K)*(u^(1/20:ℝ)*u^(-(7/8:ℝ))) by ring,
    ←Real.rpow_add hu₀,Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (u^(_ : ℝ)),←Real.rpow_mul hu₀.le]
  congr 2
  norm_num

#print axioms pratt_labels_depth_prime_log_ratio_defect
#print axioms pratt_labels_depth_path_length_replace_log_l1
end
end Pratt
