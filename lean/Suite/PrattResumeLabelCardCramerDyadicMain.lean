import Suite.PrattResumeLabelCardModelTotientNormalization
import Suite.PrattResumeLabelModelAffineInterval
import Suite.PrattResumeLabelModelTotientNormalization
import Suite.PrattResumeLabelCramerModelCoarse
import Suite.PrattResumeLabelModelNumericScales

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_label_cramer_dyadic_main_card (j : ℕ) (A B : ℝ) (hA : 0<A) (hB : 1≤B) (hBA : A≤B) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
    ∀ d : ℕ, 0<d → (d:ℝ)≤(X:ℝ)*Real.exp (-Real.sqrt U) → d.primeFactors.card≤j →
      |(∑ m∈(Finset.Icc 1 (2*X)).filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X),
        prattLabelCramer (U^B) (d*m+1)) - (X:ℝ)/(d.totient:ℝ)|≤
      K*((X:ℝ)/d)*U^(-A) := by
  obtain ⟨M,hM,HM⟩ := pratt_label_model_numeric_scales A B hA hB
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let J : ℝ := (2:ℝ)^j
  let L := (J-1)*2*J
  have hJ : 1≤J := one_le_pow₀ (by norm_num)
  have hJ₀ : 0≤J := zero_le_one.trans hJ
  have hL : 0≤L := mul_nonneg (mul_nonneg (sub_nonneg.mpr hJ) (by norm_num)) hJ₀
  refine ⟨2*M+J+L,by linarith,?_⟩
  filter_upwards [hLog.eventually HM,hLog.eventually (eventually_ge_atTop (4:ℝ)),
    (Real.tendsto_log_atTop.comp hLog).eventually (eventually_ge_atTop (1:ℝ)),
    hLog.eventually (pratt_label_model_log_square_dominated A hA.le),
    eventually_ge_atTop (1:ℕ)] with X HX hU0 hLU0 hS hX1
  dsimp only
  intro d hd hCut hCard
  let U := Real.log (X:ℝ)
  let w := U^B
  let Q := (X:ℝ)/d
  let N := prattLabelModelLength X d
  let q := prattLabelModelStart X d
  let P := prattLabelModelPrimes w
  let V := prattLabelModelWeight (P.filter (fun p=>p∣d))
  have hU : 4≤U := hU0
  have hLU : 1≤Real.log U := hLU0
  have hUp : 0<U := by linarith
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hX : 0<X := hX1
  obtain ⟨hw,k,HK⟩ := HX
  have hQ : Real.exp (Real.sqrt U)≤Q := by
    apply (le_div_iff₀ hdR).mpr
    have H := mul_le_mul_of_nonneg_left hCut (Real.exp_pos (Real.sqrt U)).le
    change _ ≤ Real.exp (Real.sqrt U)*((X:ℝ)*Real.exp (-Real.sqrt U)) at H
    rw [show Real.exp (Real.sqrt U)*((X:ℝ)*Real.exp (-Real.sqrt U))=
        (X:ℝ)*(Real.exp (Real.sqrt U)*Real.exp (-Real.sqrt U)) by ring,←Real.exp_add,
      add_neg_cancel,Real.exp_zero,mul_one] at H
    exact H
  have hExp₂ : 2≤Real.exp (Real.sqrt U) := by
    have H := Real.sqrt_le_sqrt (show (1:ℝ)≤U by linarith)
    rw [Real.sqrt_one] at H
    linarith only [Real.add_one_le_exp (Real.sqrt U),H]
  have hN := pratt_label_model_affine_length_error X d hX hd
  change |(N:ℝ)-Q|≤1 at hN
  have hN₁ : Real.exp (Real.sqrt U)/2≤(N:ℝ) := by linarith only [(abs_le.mp hN).1,hQ,hExp₂]
  have hN₂ : (N:ℝ)≤2*Q := by linarith only [(abs_le.mp hN).2,hQ,hExp₂]
  have hMain := pratt_label_cramer_model_coarse w d q N k hw
  have hBound := hMain.trans (HK (N:ℝ) hN₁)
  have hVz := pratt_label_model_totient_truncation_card j d w hd hw hCard
  have hVnn : 0≤V := pratt_label_model_prime_weight_nonneg _ (fun p hp=>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  have hV : V≤J := by
    have HBL : P.filter (fun p=>p∣d) ⊆ d.primeFactors := by
      intro p hp
      obtain ⟨hpP,hpd⟩:=Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpP).2,hpd,hd.ne'⟩
    have hVfac (p : ℕ) (hp : p∈P.filter (fun p=>p∣d)) :
        0≤(p:ℝ)/((p:ℝ)-1) ∧ (p:ℝ)/((p:ℝ)-1)≤2 := by
      have H : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (HBL hp)).two_le
      exact ⟨div_nonneg (by positivity) (by linarith),
        (div_le_iff₀ (by linarith : 0<(p:ℝ)-1)).mpr (by linarith)⟩
    calc
      _ ≤ ∏ _p∈P.filter (fun p=>p∣d),(2:ℝ) :=
        Finset.prod_le_prod (fun p hp=>(hVfac p hp).1) (fun p hp=>(hVfac p hp).2)
      _ = (2:ℝ)^((P.filter (fun p=>p∣d)).card) := by simp
      _ ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card HBL).trans hCard)
  have hTot : (X:ℝ)/(d.totient:ℝ)=Q*((d:ℝ)/(d.totient:ℝ)) := by
    unfold Q
    field_simp [hdR.ne',show (d.totient:ℝ)≠0 from by exact_mod_cast (Nat.totient_pos.mpr hd).ne']
  have hQA : 1≤Q*U^(-A) := by
    have hh : A*Real.log U≤Real.sqrt U := by
      have H : Real.log U≤(Real.log U)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hLU (show 0≤Real.log U by linarith)]
      exact (mul_le_mul_of_nonneg_left H hA.le).trans hS
    have hUQ : U^A≤Q := (show U^A≤Real.exp (Real.sqrt U) by
      rw [Real.rpow_def_of_pos hUp]
      exact Real.exp_le_exp.mpr (by linarith only [hh])).trans hQ
    rw [Real.rpow_neg hUp.le,←div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hUp _)).mpr hUQ
  have hWQ : 1/w≤U^(-A) := by
    have h : U^A≤w := Real.rpow_le_rpow_of_exponent_le (by linarith) hBA
    rw [Real.rpow_neg hUp.le,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hUp _) h
  let S := ∑ i∈Finset.range N,prattLabelCramer w (d*(q+i)+1)
  have hErr : |(N:ℝ)*V-(X:ℝ)/(d.totient:ℝ)|≤(J+L)*Q*U^(-A) := by
    rw [hTot,show (N:ℝ)*V-Q*((d:ℝ)/(d.totient:ℝ))=
      ((N:ℝ)-Q)*V-Q*((d:ℝ)/(d.totient:ℝ)-V) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hVnn,abs_of_nonneg (by positivity : 0≤Q),abs_of_nonneg hVz.1]
    calc
      _ ≤ 1*J+Q*(L/w) :=
        add_le_add (mul_le_mul hN hV hVnn (by norm_num)) (mul_le_mul_of_nonneg_left hVz.2 (by positivity))
      _ ≤ J*(Q*U^(-A))+L*Q*U^(-A) := by
        have h₁ := mul_le_mul_of_nonneg_left hQA hJ₀
        have h₂ := mul_le_mul_of_nonneg_left hWQ (show 0≤L*Q from mul_nonneg hL (by positivity))
        calc
          _ = J*1+L*Q*(1/w) := by ring
          _ ≤ _ := add_le_add h₁ h₂
      _ = _ := by ring
  rw [pratt_label_model_affine_interval_sum X d hX hd (fun m=>prattLabelCramer w (d*m+1))]
  change |S-(X:ℝ)/(d.totient:ℝ)|≤_
  rw [show S-(X:ℝ)/(d.totient:ℝ)=
    (S-(N:ℝ)*V)+((N:ℝ)*V-(X:ℝ)/(d.totient:ℝ)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hBound hErr).trans ?_)
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN₂ hM.le)
    (Real.rpow_nonneg hUp.le (-A))
  change M*(N:ℝ)*U^(-A)+ (J+L)*Q*U^(-A)≤(2*M+J+L)*Q*U^(-A)
  exact (add_le_add_right H _).trans_eq (by ring)

#print axioms pratt_label_cramer_dyadic_main_card
end
end Pratt
