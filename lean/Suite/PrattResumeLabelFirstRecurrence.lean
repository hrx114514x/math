import Suite.PrattResumeLabelFirstModelHalf
import Suite.PrattResumeLabelFirstDyad

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2800000

def prattLabelFirstResidual (N : ℕ) (f : ℕ→ℝ) : ℝ :=
  prattLabelFirstPrefix N f-prattLabelFirstMain N f

theorem pratt_label_first_half_arithmetic (X N : ℕ) (hLo : 2*X≤N) (hHi : N≤2*X+1)
    (hU : 4≤Real.log (X:ℝ)) (a : ℝ) (ha : 0<a) (ha' : a<1/2) :
    let U := Real.log (X:ℝ)
    let V := Real.log (N:ℝ)
    let s := Real.sqrt U
    0<X ∧ (X:ℝ)/s≤(X:ℝ)*U^(-a) ∧ V≤4*((X:ℝ)*U^(-a)) ∧
      (X:ℝ)*U^(-a)≤(3/4)*((N:ℝ)*V^(-a)) := by
  dsimp only
  let U := Real.log (X:ℝ)
  let V := Real.log (N:ℝ)
  let s := Real.sqrt U
  change 4≤U at hU
  have hUp : 0<U := by linarith
  have hU₁ : 1≤U := by linarith
  have hS₀ : 0<s := Real.sqrt_pos.mpr hUp
  have hSq : s^2=U := Real.sq_sqrt hUp.le
  have hS : 2≤s := by
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] using
      Real.sqrt_le_sqrt (show (2:ℝ)^2≤U by linarith)
  have hsU : s≤U/2 := by nlinarith only [hSq,hS,mul_nonneg hS₀.le (show 0≤s-2 by linarith)]
  have hX : 0<X := by
    by_contra H
    have HX : X=0 := by omega
    change 4≤Real.log (X:ℝ) at hU
    rw [HX,Nat.cast_zero,Real.log_zero] at hU
    norm_num at hU
  have hXp : 0<(X:ℝ) := by exact_mod_cast hX
  have ⟨hUV,hVU⟩ := pratt_label_log_near_double X N hX hLo hHi
  change U≤V at hUV
  change V≤U+2 at hVU
  have hVp : 0<V := hUp.trans_le hUV
  have hv2 : V≤(3/2)*U := by linarith
  have hInv : (X:ℝ)/s≤(X:ℝ)*U^(-a) := by
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hXp.le
    unfold s
    rw [Real.sqrt_eq_rpow,one_div,←Real.rpow_neg hUp.le]
    exact Real.rpow_le_rpow_of_exponent_le hU₁ (by linarith)
  have hTip : V≤4*((X:ℝ)/s) := by
    have hE : U^2≤4*(X:ℝ) := by
      have H := Real.add_one_le_exp (U/2)
      have HQ := pow_le_pow_left₀ (show 0≤U/2 by positivity)
        (show U/2≤Real.exp (U/2) by linarith) 2
      rw [←Real.exp_nat_mul,Nat.cast_ofNat,show (2:ℝ)*(U/2)=U by ring,
        Real.exp_log hXp] at HQ
      nlinarith only [HQ]
    have HH := mul_le_mul hv2 hsU hS₀.le (show 0≤(3/2:ℝ)*U by positivity)
    have HI : V*s≤4*(X:ℝ) := by nlinarith only [HH,hE,sq_nonneg U]
    rw [←mul_div_assoc]
    exact (le_div_iff₀ hS₀).mpr HI
  have hPow : V^a≤(3/2)*U^a := by
    have H := Real.rpow_le_rpow hVp.le hv2 ha.le
    rw [Real.mul_rpow (by norm_num : 0≤(3/2:ℝ)) hUp.le] at H
    have J : (3/2:ℝ)^a≤3/2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : 1≤(3/2:ℝ)) (show a≤1 by linarith)
    exact H.trans (mul_le_mul_of_nonneg_right J (Real.rpow_nonneg hUp.le _))
  have h3 : (X:ℝ)*U^(-a)≤(3/4)*((N:ℝ)*V^(-a)) := by
    have HH : (X:ℝ)*V^a≤((3/4)*(N:ℝ))*U^a := by
      have HN : 2*(X:ℝ)≤N := by exact_mod_cast hLo
      refine (mul_le_mul_of_nonneg_left hPow hXp.le).trans ?_
      have HN' : (X:ℝ)*(3/2)≤(3/4)*(N:ℝ) := by linarith
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right HN' (Real.rpow_nonneg hUp.le _)
    rw [Real.rpow_neg hUp.le,Real.rpow_neg hVp.le,
      ←div_eq_mul_inv,show (3/4:ℝ)*((N:ℝ)*(V^a)⁻¹)=((3/4)*(N:ℝ))/(V^a) by ring]
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hUp _) (Real.rpow_pos_of_pos hVp _)).mpr HH
  exact ⟨hX,hInv,hTip.trans (mul_le_mul_of_nonneg_left hInv (by norm_num)),h3⟩

theorem pratt_label_first_residual_recurrence (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,4≤Real.log (X:ℝ) ∧
      ∀ N : ℕ,2*X≤N → N≤2*X+1 →
      ∀ f : ℕ→ℝ, (∀ q,q.Prime→|f q|≤Real.log (q:ℝ)) →
      |prattLabelFirstResidual N f-prattLabelFirstResidual X f|≤K*(X:ℝ)*(Real.log (X:ℝ))^(-a)
        + |prattLabelFirstPrefix N f-prattLabelFirstPrefix X f-prattLabelFirstDyad X f| := by
  obtain ⟨K,hK,HK⟩ := pratt_label_first_moment_dyad H a ha ha'
  let E := prattLabelMertensError
  have hE : 0≤E := pratt_label_mertens_error_nonneg
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K+42+18*E,by linarith,?_⟩
  filter_upwards [HK,hLog.eventually (eventually_ge_atTop (4:ℝ))] with X HX hU
  refine ⟨hU,?_⟩
  intro N hLo hHi f hf
  let U := Real.log (X:ℝ)
  let s := Real.sqrt U
  have hU₀ : 4≤U := hU
  have hUp : 0<U := by linarith
  have hs : 0<s := Real.sqrt_pos.mpr hUp
  have hSq : s^2=U := Real.sq_sqrt hUp.le
  have hs₂ : 2≤s := by
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] using
      Real.sqrt_le_sqrt (show (2:ℝ)^2≤U by linarith)
  obtain ⟨hX,hInv,_,_⟩:=pratt_label_first_half_arithmetic X N hLo hHi hU a ha ha'
  let B₀ := ∑ q∈(prattLabelSourceCutoff X).filter Nat.Prime,f q/((q:ℝ)-1)
  let T := prattLabelFirstDyad X f
  let M := prattLabelFirstMain X f
  let Z := (X:ℝ)/U*B₀
  let J := prattLabelFirstPrefix N f-prattLabelFirstPrefix X f-T
  have hZ : |T-Z|≤K*(X:ℝ)*U^(-a) := HX f hf
  have hMZ : |M-Z|≤(2+2*E)*(X:ℝ)/s := by
    have HB := pratt_label_first_model_extend X X le_rfl hU f hf
    change |prattLabelPrimeChildModel X f-B₀|≤2*(U-U+s+2*E) at HB
    change |(X:ℝ)/U*prattLabelPrimeChildModel X f-(X:ℝ)/U*B₀|≤_
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤(X:ℝ)/U)]
    have H' : |prattLabelPrimeChildModel X f-B₀|≤(2+2*E)*s :=
      HB.trans (by nlinarith only [mul_nonneg hE (show 0≤s-2 by linarith)])
    exact (mul_le_mul_of_nonneg_left H' (by positivity)).trans_eq
      (by rw [←hSq]; field_simp [hs.ne'] <;> ring)
  have H₁ : |T-M|≤K*(X:ℝ)*U^(-a)+(2+2*E)*(X:ℝ)/s := by
    rw [show T-M=(T-Z)+(Z-M) by ring]
    exact (abs_add_le _ _).trans (add_le_add hZ (by rwa [abs_sub_comm]))
  have H₂ := pratt_label_first_model_half_step X N hLo hHi hU f hf
  let L := prattLabelFirstMain N f
  change |2*M-L|≤(40+16*E)*(X:ℝ)/s at H₂
  change |(prattLabelFirstPrefix N f-L)-(prattLabelFirstPrefix X f-M)|≤_+|J|
  rw [show (prattLabelFirstPrefix N f-L)-(prattLabelFirstPrefix X f-M)=
    ((T-M)+(2*M-L))+J by unfold J; ring]
  refine (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans
    ((add_le_add H₁ H₂).trans ?_)) _)
  calc
    _ = K*(X:ℝ)*U^(-a)+(42+18*E)*((X:ℝ)/s) := by ring
    _ ≤ K*(X:ℝ)*U^(-a)+(42+18*E)*((X:ℝ)*U^(-a)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hInv (by linarith)) _
    _ = _ := by ring

#print axioms pratt_label_first_half_arithmetic
#print axioms pratt_label_first_residual_recurrence
end
end Pratt
