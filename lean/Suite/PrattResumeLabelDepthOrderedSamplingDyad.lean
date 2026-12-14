import Suite.PrattResumeLabelDepthOrderedSamplingWeight
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2050000

/-- The actual size-biased weight on an interior k-child test, for any
fixed k, has a vanishing marked transfer error relative to the dyad's
prime-count scale. Prime labels themselves can carry arbitrary real marks. -/
theorem pratt_labels_depth_ordered_sampling_dyad (H : PrattLabelsExternalH)
    (k : ℕ) (δ M : ℝ) (hδ : 0<δ) (hδ' : δ<1) (hM : 0≤M) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ u : ℝ,U≤u → (1-δ/2)*u≤U →
      let Q := prattLabelExpPrimeCut u
      ∀ W : PrattPrimeTuple Q k→ℝ, (∀ f,|W f|≤M) →
      let S := prattLabelTupleCutWeight δ u W
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
           ∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),S f)-
        ((X:ℝ)/U)*(∑ f∈prattPrimeTupleDistinct Q k,
          S f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ))|≤K*((X:ℝ)*U^(-(5/4:ℝ))) := by
  obtain ⟨J,hJ,HJ⟩ := pratt_labels_depth_ordered_marked_dyad H k (1/4) 2 (M/δ^k) (δ/2)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
  let A := (M/δ^k)*(1+prattLabelMertensError)^k
  have hA : 0≤A := by unfold A; have H:=pratt_label_mertens_error_nonneg; positivity
  refine ⟨J*(1+A/(δ/2)),by positivity,?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [HJ,hLog.eventually (eventually_ge_atTop (max 1 ((2/δ)^2)))] with X HX hU'
  dsimp only
  intro u hu hv W hW
  let Q := prattLabelExpPrimeCut u
  let S := prattLabelTupleCutWeight δ u W
  let U := Real.log (X:ℝ)
  have hU : 1≤U := (le_max_left _ _).trans hU'
  have hu₁ : 1≤u := hU.trans hu
  have hu₀ : 0<u := by linarith
  have hU₀ : 0<U := by linarith
  have hQ (q : ℕ) (hq : q∈Q) : q.Prime := (Finset.mem_filter.mp hq).2
  have hWS (f) (hf : f∈prattPrimeTupleDistinct Q k) : |S f|≤M/δ^k :=
    pratt_label_depth_tuple_sampling_bound hQ δ u M hδ hu₀ hM W f (hW f)
  have hS (f) (hf : f∈prattPrimeTupleDistinct Q k) (hf₀ : S f≠0) :
      (prattPrimeTupleProduct f:ℝ)≤(X:ℝ)*Real.exp (-Real.sqrt U) ∧
          (δ/2)*U≤Real.log ((X:ℝ)/(prattPrimeTupleProduct f:ℝ)) := by
    have hp := pratt_label_prime_tuple_product_positive hQ f
    have hpr : 0<(prattPrimeTupleProduct f:ℝ) := by exact_mod_cast hp
    have hX : 0<(X:ℝ) := by
      by_contra! h
      have hzero : (X:ℝ)=0 := le_antisymm h (Nat.cast_nonneg X)
      have H : 1≤Real.log (X:ℝ) := hU
      rw [hzero,Real.log_zero] at H
      norm_num at H
    have H := pratt_label_depth_tuple_sampling_support hQ δ u hδ hu₀ W f hf₀
    have hδu : Real.sqrt U≤(δ/2)*u := by
      have hU₂ := (le_max_right (1:ℝ) ((2/δ)^2)).trans hU'
      have hSq := Real.sq_sqrt hU₀.le
      have hv₀ : 0≤Real.sqrt U := Real.sqrt_nonneg _
      have hAux : 2/δ≤Real.sqrt U := by
        have H := Real.sqrt_le_sqrt hU₂
        rwa [Real.sqrt_sq (by positivity : 0≤2/δ)] at H
      have hInv : Real.sqrt U≤(δ/2)*U := by
        have Hn := mul_le_mul_of_nonneg_right hAux hv₀
        rw [←pow_two, hSq] at Hn
        calc
          _ = (δ/2)*((2/δ)*Real.sqrt U) := by field_simp [hδ.ne']; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left Hn (by positivity)
      exact hInv.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    have hCut : Real.log (prattPrimeTupleProduct f:ℝ)≤U-Real.sqrt U :=
      H.trans (by nlinarith only [hv,hδu])
    constructor
    · have h := Real.exp_le_exp.mpr hCut
      rw [Real.exp_log hpr,Real.exp_sub,show Real.exp U=(X:ℝ) by unfold U; exact Real.exp_log hX,
        div_eq_mul_inv,←Real.exp_neg] at h
      exact h
    · rw [Real.log_div hX.ne' hpr.ne']
      change (δ/2)*U≤U-Real.log (prattPrimeTupleProduct f:ℝ)
      nlinarith only [H,hv,mul_le_mul_of_nonneg_left hu (by positivity : 0≤δ/2)]
  have hH := pratt_label_depth_tuple_sampling_harmonic hQ δ u M hδ hu₀ hM W
    (fun f _=>hW f)
  have hL : (∑ q∈Q,prattLabelChildMass u q/(q:ℝ))≤1+prattLabelMertensError := by
    have hP := (abs_le.mp (pratt_label_mertens_real_profile u hu₁)).2
    change (∑ q∈Q,Real.log (q:ℝ)/(q:ℝ))-u≤prattLabelMertensError at hP
    have he : (∑ q∈Q,prattLabelChildMass u q/(q:ℝ))=(∑ q∈Q,Real.log (q:ℝ)/(q:ℝ))/u := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q hq
      unfold prattLabelChildMass
      ring
    rw [he]
    apply (div_le_iff₀ hu₀).mpr
    nlinarith only [hP,mul_nonneg pratt_label_mertens_error_nonneg (show 0≤u-1 by linarith)]
  have hLp : 0≤(∑ q∈Q,prattLabelChildMass u q/(q:ℝ)) := by
    apply Finset.sum_nonneg
    intro q hq
    have H : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (hQ q hq).one_lt.le)
    unfold prattLabelChildMass
    positivity
  have hHA : (∑ f∈prattPrimeTupleDistinct Q k,|S f|/(prattPrimeTupleProduct f:ℝ))≤A :=
    hH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLp hL k) (by positivity))
  have HH := HX Q S hQ hWS hS
  refine HH.trans ?_
  have hT : (X:ℝ)*U^(-(2:ℝ))≤(X:ℝ)*U^(-(5/4:ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU (by norm_num)) (Nat.cast_nonneg X)
  have he : ((X:ℝ)*U^(-(1/4:ℝ))/((δ/2)*U))*A=
      (A/(δ/2))*((X:ℝ)*U^(-(5/4:ℝ))) := by
    have HH := Real.rpow_sub hU₀ (-(1/4:ℝ)) 1
    rw [Real.rpow_one] at HH
    have HE : (-(1/4:ℝ))-1=-(5/4:ℝ) := by norm_num
    rw [HE] at HH
    calc
      _ = (A/(δ/2))*((X:ℝ)*(U^(-(1/4:ℝ))/U)) := by ring
      _ = _ := by rw [←HH]
  have hF := (mul_le_mul_of_nonneg_left hHA (show 0≤(X:ℝ)*U^(-(1/4:ℝ))/((δ/2)*U) by positivity)).trans_eq he
  exact (mul_le_mul_of_nonneg_left (add_le_add hT hF) hJ.le).trans_eq (by ring)

#print axioms pratt_labels_depth_ordered_sampling_dyad
end
end Pratt
