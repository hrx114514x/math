import Suite.PrattV40QuantitativeStationaryActualRowMean
import Suite.PrattV40QuantitativeGeometricLogStarScale
import Suite.PrattV40QuantitativeLogStarGainRate
import Suite.PrattV40QuantitativeActualSourceGeometricGain
import Suite.PrattV40QuantitativeShiftedCheapTally

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

theorem source_tsum_remaining_probability {ι : Type*}
    (w : ι→ℝ≥0∞) (E : ι→Prop)
    (h : (∑' u,w u)=1) (δ : ℝ≥0∞)
    (hD : (∑' u,if E u then w u else 0)≤δ) :
    1-δ≤∑' u,if E u then 0 else w u := by
  apply tsub_le_iff_right.mpr
  have he (u : ι) :
      w u=(if E u then w u else 0)+(if E u then 0 else w u) := by split <;> simp
  conv_lhs => rw [←h]
  rw [show (∑' u,w u)=(∑' u,if E u then w u else 0)+(∑' u,if E u then 0 else w u) by
    rw [←ENNReal.tsum_add]; exact tsum_congr he]
  simpa [add_comm] using add_le_add_right hD (∑' u,if E u then 0 else w u)

theorem source_full_cost_map_ennreal_log (w : List ℕ) :
    (w.map (fun m : ℕ=>ENNReal.ofReal (Real.log (m:ℝ)))).sum=ENNReal.ofReal (sourceFullWordLog w) := by
  have H (m : ℕ) : 0≤Real.log (m:ℝ) := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hm)
  induction w with
  | nil => simp [sourceFullWordLog]
  | cons m w ih =>
    change ENNReal.ofReal (Real.log (m:ℝ))+(w.map (fun m : ℕ=>ENNReal.ofReal (Real.log (m:ℝ)))).sum =
      ENNReal.ofReal (Real.log (m:ℝ)+sourceFullWordLog w)
    rw [ih,←ENNReal.ofReal_add (H m) ((sourceCappedWordCost_nonneg 0 le_rfl w).trans (sourceCappedWordCost_le_log 0 w))]

theorem source_finite_stationary_logstar_gain :
    ∃ c γ : ℝ,0<c ∧ 0<γ ∧ ∀ᶠ y : ℝ in atTop,
      ∀ (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (ν : Pratt.PrattFKLState P→ℝ≥0∞),
      sourceAllPrimesThrough P y→sourceSmoothStationary hP ν →
      ENNReal.ofReal (c*Real.exp (γ*(sourceLogStar y:ℝ))) ≤
        ∑' b,ν b*ENNReal.ofReal (sourceSmoothLogD b) := by
  obtain ⟨ρ,hρ,hρ1,A₀,hA₀,H⟩ := actual_source_geometric_gain
  let γ := Real.log (1+ρ)/10
  let c := 1/(8*(1+ρ))
  have hγ : 0<γ := (source_logstar_rate_exact 0 ρ hρ).1
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,γ,hc,hγ,?_⟩
  filter_upwards [source_geometric_stage_below_log_fourth_root A₀ hA₀,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (2:ℝ)]
    with y hy hLogY hY
  intro P hP ν HP hν
  let j := sourceLogStar y/10
  let A := prattStageCap A₀ j
  let n := Nat.ceil A
  let μ := (1+ρ)^j/2
  let cost (m : ℕ) := ENNReal.ofReal (Real.log (m:ℝ))
  have hμ : 0≤μ := by dsimp [μ]; positivity
  have hA : 1≤A := by
    have H := prattStageCap_growth A₀ (by linarith) j
    have H' : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right H' (show 0≤A₀ by linarith)]
  have hn : A≤(n:ℝ) := Nat.le_ceil _
  have hn0 : (n:ℝ≥0∞)≠0 := by
    have hN : n≠0 := by
      intro h
      rw [h,Nat.cast_zero] at hn
      linarith
    exact Nat.cast_ne_zero.mpr hN
  have hnT : (n:ℝ≥0∞)≠⊤ := ENNReal.natCast_ne_top _
  have hYpow : (Real.log y)^(1/4:ℝ)≤Real.log y := by
    simpa using Real.rpow_le_rpow_of_exponent_le hLogY (by norm_num : (1/4:ℝ)≤1)
  have hy' : A≤y := hy.trans (hYpow.trans
      (by linarith [Real.log_le_sub_one_of_pos (show 0<y by linarith)]))
  have hExp : Real.exp (-((n:ℝ)/A))≤1/2 := by
    have h := (le_div_iff₀ (show 0<A by linarith)).mpr (show 1*A≤(n:ℝ) by simpa using hn)
    exact (Real.exp_le_exp.mpr (show -((n:ℝ)/A)≤-1 by linarith)).trans (by
      rw [Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1]))
  have Hexpect (b : Pratt.PrattFKLState P) :
      ENNReal.ofReal (μ*n/2)≤sourceSmoothHistoryMean hP cost n b := by
    let w (v : SmoothHistory P hP n b) := smoothHistoryWeight hP n b v
    let E (v : SmoothHistory P hP n b) :=
      sourceWordDeficient A μ n (smoothHistoryWord hP n b v)
    have Hdef := (H j y P hP n b HP hy' hn).trans (ENNReal.ofReal_le_ofReal hExp)
    have Hgood := source_tsum_remaining_probability w E (smoothHistoryLaw_total P hP n b)
      (ENNReal.ofReal (1/2)) Hdef
    have hHalf : ENNReal.ofReal (1/2:ℝ)≤∑' v,if E v then 0 else w v := by
      refine (show ENNReal.ofReal (1/2:ℝ)≤1-ENNReal.ofReal (1/2:ℝ) from ?_).trans Hgood
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by norm_num)]
      norm_num
    have hN (v : SmoothHistory P hP n b) :
        ENNReal.ofReal (μ*n)*(if E v then 0 else w v)≤
          w v*((smoothHistoryWord hP n b v).map cost).sum := by
      split_ifs with hv
      · simp
      · have H := (le_of_not_ge hv).trans (sourceCappedWordCost_le_log A (smoothHistoryWord hP n b v))
        rw [mul_comm]
        exact mul_le_mul_left' (by
          change ENNReal.ofReal (μ*n)≤_
          rw [source_full_cost_map_ennreal_log]
          exact ENNReal.ofReal_le_ofReal H) _
    calc
      _ = ENNReal.ofReal (μ*n)*ENNReal.ofReal (1/2:ℝ) := by
        rw [←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (μ*n)*(∑' v,if E v then 0 else w v) := mul_le_mul_left' hHalf _
      _ ≤ _ := by
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum hN
  have HL : ENNReal.ofReal (μ*n/2)≤
      (n:ℝ≥0∞)*(∑' b,ν b*sourceSmoothChoiceMean hP cost b) := by
    rw [←source_smooth_stationary_actual_mean hP ν hν cost n,←one_mul (ENNReal.ofReal _),←hν.1,
      ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum (fun b=>mul_le_mul_left' (Hexpect b) _)
  have HR : (∑' b,ν b*sourceSmoothChoiceMean hP cost b)≤
      2*(∑' b,ν b*ENNReal.ofReal (sourceSmoothLogD b)) := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro b
    have hD : 0≤sourceSmoothLogD b := Finset.sum_nonneg (fun p _=>
      Real.log_nonneg (by exact_mod_cast (hP p.val.val p.val.property).one_lt.le))
    have hEq : ENNReal.ofReal (2*sourceSmoothLogD b)=2*ENNReal.ofReal (sourceSmoothLogD b) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num
    exact (mul_le_mul_left' (source_smoothChoice_log_mean_bound P hP b) (ν b)).trans_eq (by rw [hEq]; ac_rfl)
  have Hbig := HL.trans (mul_le_mul_left' HR (n:ℝ≥0∞))
  have hL : ENNReal.ofReal (μ*n/2)=(n:ℝ≥0∞)*ENNReal.ofReal (μ/2) := by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [hL] at Hbig
  have HC := mul_le_mul_left' Hbig ((n:ℝ≥0∞)⁻¹)
  rw [←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel hn0 hnT,one_mul,one_mul] at HC
  let M := ∑' b,ν b*ENNReal.ofReal (sourceSmoothLogD b)
  have Hfinal : ENNReal.ofReal (μ/4)≤M := by
    have HH := mul_le_mul_left' HC (ENNReal.ofReal (1/2:ℝ))
    have h2 : ENNReal.ofReal (1/2:ℝ)*(2:ℝ≥0∞)=1 := by
      rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [←mul_assoc,h2,one_mul,←ENNReal.ofReal_mul (by norm_num)] at HH
    convert HH using 1 <;> congr 1 <;> ring
  exact (ENNReal.ofReal_le_ofReal (by
    have H := (source_logstar_rate_exact (sourceLogStar y) ρ hρ).2
    simpa [μ,c,γ,j,div_div,show (2:ℝ)*4=8 by norm_num] using H)).trans Hfinal

#print axioms source_finite_stationary_logstar_gain
end
end QuantitativePratt
