import Suite.PrattResumeLabelFirstNat

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- The original equation (first) at arbitrary real x, not just dyads
or integer endpoints. Finsets use floor x exactly. -/
theorem pratt_labels_first_moment_source (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ x : ℝ, 1≤x → 4≤Real.log x →
      ∀ f : ℕ→ℝ, (∀ q,q.Prime→|f q|≤Real.log (q:ℝ)) →
        |prattLabelFirstPrefix ⌊x⌋₊ f-(x/Real.log x)*prattLabelPrimeChildModel ⌊x⌋₊ f|≤
          K*x*(Real.log x)^(-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_first_moment_nat H a ha ha'
  refine ⟨2*K+10,by linarith,?_⟩
  intro x hx hL f hf
  let u := Real.log x
  let N := ⌊x⌋₊
  let n : ℝ := N
  let v := Real.log n
  have hp : 0<x := by linarith
  have hu : 0<u := by change 4≤u at hL; linarith
  have hu₁ : 1≤u := by change 4≤u at hL; linarith
  have hXu : u≤x := by
    have H := Real.add_one_le_exp u
    rw [Real.exp_log hp] at H
    linarith
  have hn : n≤x := Nat.floor_le hp.le
  have hn' : x<n+1 := Nat.lt_floor_add_one _
  have hn₀ : 0<n := by change 4≤u at hL; linarith
  have hn₂ : 2≤N := by
    have H : (2:ℝ)≤n := by change 4≤u at hL; linarith
    dsimp [n] at H
    exact_mod_cast H
  have hvu : v≤u := Real.log_le_log hn₀ hn
  have huv : u≤v+1 := by
    have h : x≤2*n := by change 4≤u at hL; linarith
    have H := Real.log_le_log hp h
    rw [Real.log_mul (by norm_num) hn₀.ne'] at H
    change u≤Real.log 2+v at H
    linarith only [H,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hv₃ : 3≤v := by change 4≤u at hL; linarith
  have hv : 0<v := by linarith
  have Hφ : n*v^(-a)≤2*(x*u^(-a)) := by
    have H : u^a≤2*v^a := by
      have HS := Real.rpow_le_rpow hu.le (show u≤2*v by linarith) ha.le
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hv.le] at HS
      have HT : (2:ℝ)^a≤2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1:ℝ)≤2) (show a≤1 by linarith)
      exact HS.trans (mul_le_mul_of_nonneg_right HT (Real.rpow_nonneg hv.le _))
    have HH := mul_le_mul hn H (Real.rpow_nonneg hu.le a) (by positivity : 0≤x)
    rw [Real.rpow_neg hv.le,Real.rpow_neg hu.le,←div_eq_mul_inv]
    rw [show 2*(x*(u^a)⁻¹)=(2*x)/(u^a) by ring]
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos hu _)).mpr
      (HH.trans_eq (by ring))
  have hDiff : |x/u-n/v|≤1/u+n/(u*v) := by
    rw [show x/u-n/v=(x-n)/u-n*(u-v)/(u*v) by field_simp [hu.ne',hv.ne']; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hn) hu.le),
      abs_of_nonneg (div_nonneg (mul_nonneg hn₀.le (sub_nonneg.mpr hvu)) (by positivity))]
    exact add_le_add (div_le_div_of_nonneg_right (by linarith only [hn']) hu.le)
      (div_le_div_of_nonneg_right (by
        have H := mul_le_mul_of_nonneg_left (show u-v≤1 by linarith) hn₀.le
        linarith only [H]) (by positivity))
  let B := prattLabelPrimeChildModel N f
  have hB : |B|≤(14/3)*v := by
    have H0 : 0<N := by omega
    have H := pratt_label_prime_child_model_rough N H0 f hf
    change |B|≤2*(v+4*Real.log 2) at H
    exact H.trans (by linarith only [hv₃,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])
  have hAdj : |(n/v-x/u)*B|≤10*x*u^(-a) := by
    have H := mul_le_mul hDiff hB (abs_nonneg _) (show 0≤1/u+n/(u*v) by positivity)
    rw [abs_mul,abs_sub_comm (n/v)]
    refine H.trans ?_
    rw [show (1/u+n/(u*v))*((14/3:ℝ)*v)=(14/3)*(v/u+n/u) by
      field_simp [hu.ne',hv.ne']; ring]
    have HV : v/u≤1 := (div_le_one hu).mpr hvu
    have HN : n/u≤x/u := div_le_div_of_nonneg_right hn hu.le
    have HX : 1≤x/u := (le_div_iff₀ hu).mpr (by linarith only [hXu])
    have H₁ : v/u+n/u≤2*(x/u) := by linarith only [HV,HN,HX]
    have Hi : 1/u≤u^(-a) := by
      rw [one_div,←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hu₁ (by linarith)
    have H₂ : x/u≤x*u^(-a) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left Hi hp.le
    refine (mul_le_mul_of_nonneg_left (H₁.trans (mul_le_mul_of_nonneg_left H₂ (by norm_num)))
      (by norm_num : 0≤(14/3:ℝ))).trans ?_
    calc
      _ = (28/3)*(x*u^(-a)) := by ring
      _ ≤ 10*(x*u^(-a)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  let S := prattLabelFirstPrefix N f
  have HN := HK N hn₂ f hf
  change |S-(n/v)*B|≤K*n*v^(-a) at HN
  change |S-(x/u)*B|≤(2*K+10)*x*u^(-a)
  rw [show S-(x/u)*B=(S-(n/v)*B)+(n/v-x/u)*B by ring]
  refine (abs_add_le _ _).trans ((add_le_add HN hAdj).trans ?_)
  exact (add_le_add_right ((show K*n*v^(-a)=K*(n*v^(-a)) by ring).le.trans
    (mul_le_mul_of_nonneg_left Hφ hK.le)) _).trans_eq (by ring)

#print axioms pratt_labels_first_moment_source
end
end Pratt
