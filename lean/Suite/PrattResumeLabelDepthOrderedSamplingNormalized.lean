import Suite.PrattResumeLabelDepthOrderedSamplingPrefix
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

/-- The literal arbitrary-k marked interior sample over the actual uniform
prime prefix, not the auxiliary dyad or exponential-weighted model. -/
theorem pratt_labels_depth_ordered_sampling_normalized (H : PrattLabelsExternalH)
    (k : ℕ) (δ M : ℝ) (hδ : 0<δ) (hδ' : δ<1) (hM : 0≤M) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop, let Q := prattLabelExpPrimeCut u
      ∀ W : PrattPrimeTuple Q k→ℝ, (∀ f,|W f|≤M) →
      let S := prattLabelTupleCutWeight δ u W
      let Model := ∑ f∈prattPrimeTupleDistinct Q k,
        S f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)
      |(∑ p∈Q,∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),S f)/
            (Q.card:ℝ)-Model|≤K*u^(-(1/4:ℝ)) := by
  obtain ⟨J,hJ,HJ⟩ := pratt_labels_depth_ordered_sampling_prefix_unnormalized H k δ M hδ hδ' hM
  obtain ⟨L,hL,HL⟩ := pratt_labels_depth_prime_normalization_rate H
  let D := (2:ℝ)^k*(M/δ^k)*(1+prattLabelMertensError)^k
  have hD : 0≤D := by unfold D; have h:=pratt_label_mertens_error_nonneg; positivity
  refine ⟨6*J+6*(2+L)*D,by positivity,?_⟩
  filter_upwards [HJ,HL,pratt_labels_prime_count_real_lower H,
    pratt_label_depth_sampling_prefix_scales δ hδ hδ'] with u HJu HLu hP hSc
  obtain ⟨hu,hT,hN,hTM,hTI,hLS⟩:=hSc
  let Q := prattLabelExpPrimeCut u
  let N := ⌊Real.exp u⌋₊
  let C := (Q.card:ℝ)
  have hu₀ : 0<u := by linarith
  have hC : 0<C := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hP
  have hNC : (N:ℝ)≤Real.exp u := Nat.floor_le (Real.exp_pos _).le
  intro Q' W hW
  let S := prattLabelTupleCutWeight δ u W
  let F := ∑ p∈Q,∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),S f
  let Model := ∑ f∈prattPrimeTupleDistinct Q k,S f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)
  have hM' : |Model|≤D := pratt_label_depth_sampling_model_uniform k δ M u hδ hM hu W hW
  have hTail : Real.exp (-u)≤2*u^(-(5/4:ℝ)) := by
    let T := prattLabelSamplingThreshold u
    have hT₀ : 0<(T:ℝ) := by exact_mod_cast hT
    have hF : (T:ℝ)≤Real.exp u :=
      (Nat.floor_le (Real.exp_pos (u-Real.sqrt u)).le).trans
        (Real.exp_le_exp.mpr (sub_le_self _ (Real.sqrt_nonneg _)))
    rw [Real.exp_neg,←one_div]
    exact (div_le_div_of_nonneg_left (by norm_num) hT₀ hF).trans hTI
  let τ := u*Real.exp (-u)*C
  have hτ : |τ-1|≤L*u^(-(2/5:ℝ)) := HLu
  have hFloor : |(N:ℝ)-Real.exp u|≤1 := by
    have e : Real.exp u<(N:ℝ)+1 := Nat.lt_floor_add_one (Real.exp u)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hP' : Real.exp u≤6*(u*C) := by
    have H := (div_le_iff₀ (by positivity : (0:ℝ)<6*u)).mp hP
    exact H.trans_eq (by ring)
  have hτ' : |(N:ℝ)/(u*C)-1|≤6*(2+L)*u^(-(1/4:ℝ)) := by
    have he : (N:ℝ)/(u*C)-1=(Real.exp (-u)*((N:ℝ)-Real.exp u)+(1-τ))*(Real.exp u/(u*C)) := by
      unfold τ
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos _).ne',hu₀.ne',hC.ne'] <;> ring
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤Real.exp u/(u*C))]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
    rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_sub_comm (1:ℝ)]
    have h₂ : Real.exp u/(u*C)≤6 := (div_le_iff₀ (by positivity)).mpr hP'
    have H := add_le_add ((mul_le_mul_of_nonneg_left hFloor (Real.exp_pos (-u)).le).trans_eq (mul_one (Real.exp (-u)))) hτ
    refine (mul_le_mul H h₂ (by positivity) (by positivity)).trans ?_
    have hl₁ : Real.exp (-u)≤2*u^(-(1/4:ℝ)) := hTail.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)) (by norm_num))
    have hl₂ : L*u^(-(2/5:ℝ))≤L*u^(-(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)) hL.le
    exact (mul_le_mul_of_nonneg_right (add_le_add hl₁ hl₂) (by norm_num)).trans_eq (by ring)
  have hF : |F-(N:ℝ)/u*Model|≤J*(N:ℝ)*u^(-(5/4:ℝ)) := by
    exact (HJu W hW).trans_eq (by ring)
  have hF' : |F-(N:ℝ)/u*Model|/C≤6*J*u^(-(1/4:ℝ)) := by
    refine (div_le_div_of_nonneg_right hF hC.le).trans ?_
    have hNC' : (N:ℝ)/C≤6*u := by
      apply (div_le_iff₀ hC).mpr
      exact (hNC.trans hP').trans_eq (by ring)
    have he : J*(N:ℝ)*u^(-(5/4:ℝ))/C=J*u^(-(5/4:ℝ))*((N:ℝ)/C) := by ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left hNC' (by positivity)).trans_eq ?_
    have he : u^(-(5/4:ℝ))*u=u^(-(1/4:ℝ)) := by
      have HH := Real.rpow_add hu₀ (-(5/4:ℝ)) 1
      rw [Real.rpow_one,show -(5/4:ℝ)+1=-(1/4:ℝ) by norm_num] at HH
      exact HH.symm
    rw [show J*u^(-(5/4:ℝ))*(6*u)=6*J*(u^(-(5/4:ℝ))*u) by ring,he]
  change |F/C-Model|≤_
  rw [show F/C-Model=(F-(N:ℝ)/u*Model)/C+((N:ℝ)/(u*C)-1)*Model by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hC,abs_mul]
  exact (add_le_add hF' (mul_le_mul hτ' hM' (abs_nonneg _) (by positivity))).trans_eq (by ring)

#print axioms pratt_labels_depth_ordered_sampling_normalized
end
end Pratt
