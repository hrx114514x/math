import Suite.PrattResumeLabelDepthOrderedSamplingDyad
import Suite.PrattResumeLabelDepthSamplingModelBudget
import Suite.PrattResumeLabelDepthSamplingPrefixScales
import Suite.PrattResumeLabelGenericSignedDyadCumulative
import Suite.PrattResumeLabelDepthPrimeNormRate
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2700000

theorem pratt_label_sampling_source_scale_bounds (u U : ℝ) (hu : 1≤u)
    (hU : u/2≤U) (hU' : U≤u) (hΔ : u-U≤2*Real.sqrt u) :
    U^(-(5/4:ℝ))≤4*u^(-(5/4:ℝ)) ∧
    0≤1/U-1/u ∧ 1/U-1/u≤4*u^(-(5/4:ℝ)) := by
  have hu₀ : 0<u := by linarith
  have hU₀ : 0<U := by linarith
  have H := Real.rpow_le_rpow_of_nonpos (show 0<u/2 by positivity) hU (show -(5/4:ℝ)≤0 by norm_num)
  have he : (u/2)^(-(5/4:ℝ))=(2:ℝ)^(5/4:ℝ)*u^(-(5/4:ℝ)) := by
    rw [Real.div_rpow hu₀.le (by norm_num)]
    nth_rw 1 [Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
    rw [div_inv_eq_mul,mul_comm]
  rw [he] at H
  have H₂ : (2:ℝ)^(5/4:ℝ)≤4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (5/4:ℝ)≤2)
    simpa only [Real.rpow_two,show (2:ℝ)^2=4 by norm_num] using h
  refine ⟨H.trans (mul_le_mul_of_nonneg_right H₂ (by positivity)),?_⟩
  have he' : 1/U-1/u=(u-U)/(u*U) := by field_simp [hU₀.ne',hu₀.ne'] <;> ring_nf <;> simp
  rw [he']
  refine ⟨div_nonneg (sub_nonneg.mpr hU') (by positivity),?_⟩
  refine (div_le_div_of_nonneg_right hΔ (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<u*(u/2))
    (mul_le_mul_of_nonneg_left hU hu₀.le)).trans ?_
  have h : 2*Real.sqrt u/(u*(u/2))=4*u^(-(3/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    have hR := Real.rpow_sub hu₀ (1/2) 2
    rw [Real.rpow_two,show (1/2:ℝ)-2=-(3/2:ℝ) by norm_num] at hR
    calc
      _ = 4*(u^(1/2:ℝ)/u^2) := by ring
      _ = _ := by rw [hR]
  rw [h]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)) (by norm_num)

theorem pratt_labels_depth_ordered_sampling_prefix_unnormalized (H : PrattLabelsExternalH)
    (k : ℕ) (δ M : ℝ) (hδ : 0<δ) (hδ' : δ<1) (hM : 0≤M) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop, let Q := prattLabelExpPrimeCut u
      let N := ⌊Real.exp u⌋₊
      ∀ W : PrattPrimeTuple Q k→ℝ, (∀ f,|W f|≤M) →
      let S := prattLabelTupleCutWeight δ u W
      let Model := ∑ f∈prattPrimeTupleDistinct Q k,
        S f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)
      |(∑ p∈Q,∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),S f)-
        ((N:ℝ)/u)*Model|≤K*(N:ℝ)*u^(-(5/4:ℝ)) := by
  obtain ⟨J,hJ,HJ⟩:=pratt_labels_depth_ordered_sampling_dyad H k δ M hδ hδ' hM
  obtain ⟨X₀,HX₀⟩:=eventually_atTop.mp HJ
  let C := M/δ^k
  let D := (2:ℝ)^k*(M/δ^k)*(1+prattLabelMertensError)^k
  have hC : 0≤C := by unfold C; positivity
  have hD : 0≤D := by unfold D; have H0 := pratt_label_mertens_error_nonneg; positivity
  let K := 4*J+4*D+6*(C+D)+1
  have hK : 0<K := by unfold K; linarith
  refine ⟨K,hK,?_⟩
  have hScales := pratt_label_depth_sampling_prefix_scales δ hδ hδ'
  have hSmall := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/4)
  filter_upwards [hScales,hSmall.eventually (Iic_mem_nhds
    (show 0<1/(2*((X₀:ℝ)+1)) by positivity))] with u Hu hS
  dsimp only at Hu ⊢
  obtain ⟨hu,hT,hN,hTmax,hTinv,hLog⟩:=Hu
  let Q := prattLabelExpPrimeCut u
  let T := prattLabelSamplingThreshold u
  let N := ⌊Real.exp u⌋₊
  let r := u^(-(5/4:ℝ))
  have hu₀ : 0<u := by linarith
  have hT₀ : 0<(T:ℝ) := by exact_mod_cast hT
  have hN₀ : 0<(N:ℝ) := (show (0:ℝ)<Real.exp u/2 by positivity).trans_le hN
  have hr : 0≤r := by unfold r; positivity
  have hXT : X₀≤T := by
    have h := (show 1/(T:ℝ)≤2*r from hTinv).trans (by
      have he : r≤1/(2*((X₀:ℝ)+1)) := hS
      have h := mul_le_mul_of_nonneg_left he (show (0:ℝ)≤2 by norm_num)
      convert h using 1 <;> ring)
    rw [show 2*(1/(2*((X₀:ℝ)+1)))=1/((X₀:ℝ)+1) by
      field_simp [show (X₀:ℝ)+1≠0 by positivity] <;> ring] at h
    have H := (one_div_le_one_div hT₀ (by positivity : 0<(X₀:ℝ)+1)).mp h
    have H' : (X₀:ℝ)≤T := by linarith
    exact_mod_cast H'
  intro W hW
  let S := prattLabelTupleCutWeight δ u W
  let A (p : ℕ) := ∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p), S f
  let Mod := ∑ f∈prattPrimeTupleDistinct Q k,S f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)
  let F (p : ℕ) : ℂ := if p.Prime then (A p:ℂ) else 0
  let Z : ℂ := (Mod/u:ℝ)
  have hQ (q : ℕ) (hq : q∈Q) : q.Prime := (Finset.mem_filter.mp hq).2
  have hMert : (∑ q∈Q,prattLabelChildMass u q/(q:ℝ))≤1+prattLabelMertensError := by
    have H := (abs_le.mp (pratt_label_mertens_real_profile u hu)).2
    change (∑ q∈Q,Real.log (q:ℝ)/(q:ℝ))-u≤prattLabelMertensError at H
    have he : (∑ q∈Q,prattLabelChildMass u q/(q:ℝ))=(∑ q∈Q,Real.log (q:ℝ)/(q:ℝ))/u := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q hq
      unfold prattLabelChildMass
      ring
    rw [he]
    apply (div_le_iff₀ hu₀).mpr
    nlinarith only [H,mul_nonneg pratt_label_mertens_error_nonneg (show 0≤u-1 by linarith)]
  have hMert₀ : 0≤(∑ q∈Q,prattLabelChildMass u q/(q:ℝ)) := by
    apply Finset.sum_nonneg
    intro q hq
    have hL : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (hQ q hq).one_lt.le)
    unfold prattLabelChildMass
    positivity
  have hMod : |Mod|≤D := by
    refine (pratt_label_depth_sampling_totient_mass_bound hQ δ u M hδ hu₀ hM W
      (fun f _=>hW f)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMert₀ hMert k) (by positivity)
  have hF (p : ℕ) (hp : p≤N) : ‖F p‖≤C := by
    unfold F
    split_ifs with hp'
    · have qU : (p:ℝ)≤Real.exp u := (show (p:ℝ)≤N by exact_mod_cast hp).trans (Nat.floor_le (Real.exp_pos _).le)
      have hL := (Real.log_le_log (by exact_mod_cast hp'.pos) qU).trans_eq (Real.log_exp u)
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact pratt_label_depth_sampling_actual_root_bound hQ p hp' δ u M hδ hu₀ hM hL W (fun f _=>hW f)
    · rw [norm_zero]; exact hC
  have hZ : ‖Z‖≤D := by
    unfold Z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hu₀]
    exact (div_le_div_of_nonneg_right hMod hu₀.le).trans ((div_le_iff₀ hu₀).mpr
      (by nlinarith only [mul_nonneg hD (show 0≤u-1 by linarith)]))
  have hDyad (X : ℕ) (hXT' : T≤X) (hXN : 2*X≤N) :
      ‖(∑ p∈Finset.Icc (X+1) (2*X),F p)-(X:ℂ)*Z‖≤(X:ℝ)*(4*(J+D)*r) := by
    let U := Real.log (X:ℝ)
    obtain ⟨HL₁,HL₂,HL₃⟩:=hLog X hXT' (by omega)
    have hU₁ : u/2≤U := by
      have hh := mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤1-δ/2 by linarith) hu₀.le
      unfold U
      linarith only [hh,HL₁]
    have hU₀ : 0<U := by linarith
    obtain ⟨HB,hDiff,hDiff'⟩:=pratt_label_sampling_source_scale_bounds u U hu hU₁ HL₂ HL₃
    have HH := HX₀ X (hXT.trans hXT') u HL₂ HL₁ W hW
    have he : (∑ p∈Finset.Icc (X+1) (2*X),F p)=
      (((∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,A p):ℝ):ℂ) := by
      unfold F
      rw [Finset.sum_filter,Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp
    rw [he,show (X:ℂ)*Z=((X:ℝ)/u*Mod:ℝ) by unfold Z; push_cast; ring,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    let e := ∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,A p
    change |e-(X:ℝ)/u*Mod|≤_
    rw [show e-(X:ℝ)/u*Mod=(e-(X:ℝ)/U*Mod)+(X:ℝ)*(1/U-1/u)*Mod by ring]
    have H₁ := (show |e-(X:ℝ)/U*Mod|≤J*((X:ℝ)*U^(-(5/4:ℝ))) from HH).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left HB (Nat.cast_nonneg _)) hJ.le)
    have H₂ : |(X:ℝ)*(1/U-1/u)*Mod|≤(X:ℝ)*(4*r)*D := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg X),abs_of_nonneg hDiff]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hDiff' (Nat.cast_nonneg X)) hMod (abs_nonneg _) (by positivity)
    exact ((abs_add_le _ _).trans (add_le_add H₁ H₂)).trans_eq (by ring)
  have hSmall (n : ℕ) (hn : n≤N) (hnT : n/2<T) :
      ‖(∑ p∈Finset.Icc 1 n,F p)-(n:ℂ)*Z‖≤4*(N:ℝ)*r*(C+D) := by
    have hSum : ‖∑ p∈Finset.Icc 1 n,F p‖≤(n:ℝ)*C :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun p hp=>hF p ((Finset.mem_Icc.mp hp).2.trans hn))).trans_eq (by
        rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]; simp))
    have hM₀ : ‖(n:ℂ)*Z‖≤(n:ℝ)*D := by
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)
    have hI : (n:ℝ)≤(2:ℝ)*T := by exact_mod_cast (show n≤2*T by omega)
    exact ((norm_sub_le _ _).trans (add_le_add hSum hM₀)).trans (by
      have h := mul_le_mul_of_nonneg_right ((hI.trans (mul_le_mul_of_nonneg_left hTmax (by norm_num))).trans_eq
        (by ring : 2*(2*(N:ℝ)*r)=4*(N:ℝ)*r)) (add_nonneg hC hD)
      nlinarith only [h])
  have hOdd (n : ℕ) (hn : n≤N) (hTn : T≤n/2) (hn' : n≠2*(n/2)) :
      ‖F n-Z‖≤((n/2:ℕ):ℝ)*(2*(C+D)*r) := by
    have H : 1≤((n/2:ℕ):ℝ)*(2*r) := by
      have he : (T:ℝ)≤((n/2:ℕ):ℝ) := by exact_mod_cast hTn
      have H := (div_le_iff₀ hT₀).mp hTinv
      exact H.trans ((mul_le_mul_of_nonneg_left he (show 0≤2*r by positivity)).trans_eq (by ring))
    calc
      ‖F n-Z‖≤C+D := (norm_sub_le _ _).trans (add_le_add (hF _ hn) hZ)
      _ ≤ (C+D)*(((n/2:ℕ):ℝ)*(2*r)) := by
        have HH := mul_le_mul_of_nonneg_left H (add_nonneg hC hD)
        simpa only [mul_one] using HH
      _ = _ := by ring
  have HH := pratt_label_complex_dyadic_half_cumulative F N T Z (4*(N:ℝ)*r*(C+D))
      (4*(J+D)*r) (2*(C+D)*r) (by positivity) (by positivity) (by positivity) hSmall hDyad hOdd
  have he : (∑ p∈Finset.Icc 1 N,F p)=(((∑ p∈Q,A p):ℝ):ℂ) := by
    unfold Q F
    rw [prattLabelExpPrimeCut,Finset.sum_filter,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp
  rw [he,show (N:ℂ)*Z=((N:ℝ)/u*Mod:ℝ) by unfold Z; push_cast; ring,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at HH
  exact HH.trans (by unfold K; nlinarith only [mul_nonneg hN₀.le hr])

#print axioms pratt_labels_depth_ordered_sampling_prefix_unnormalized
end
end Pratt
