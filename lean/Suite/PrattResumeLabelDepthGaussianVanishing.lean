import Suite.PrattResumeLabelDepthGaussianEnvelope
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1400000

theorem pratt_label_depth_vanishing_gaussian_envelope (W k : ℝ)
    (hW : 0≤W) (hk : 0<k) (Y : ℝ→ℝ→ℝ)
    (hI : ∀ T>0,IntervalIntegrable (Y T) volume (-W) W)
    (hY : ∀ δ>0, ∃ M η : ℝ,0≤M ∧ 0<η ∧
      ∀ᶠ T : ℝ in atTop,∀ t∈Icc (-W) W,
        0≤Y T t ∧ Y T t≤δ*Real.exp (-T*k*t^2)+M*Real.exp (-η*T)) :
    Tendsto (fun T=>Real.sqrt T*(∫ t in -W..W,Y T t)) atTop (𝓝 0) := by
  have hWW : -W≤W := by linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨M,η,hM,hη,HY⟩:=hY 1 (by norm_num)
    filter_upwards [HY] with T HT
    exact ha.trans_le (mul_nonneg (Real.sqrt_nonneg _) (intervalIntegral.integral_nonneg hWW
      (fun t ht=>(HT t ht).1)))
  · intro b hb
    let G := Real.sqrt (Real.pi/k)
    let δ := b/(2*(G+1))
    have hG : 0≤G := by unfold G; positivity
    have hδ : 0<δ := by unfold δ; positivity
    have hδB : δ*G<b/2 := by
      unfold δ
      rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity : 0<2*(G+1)) (by norm_num)]
      nlinarith only [hb]
    obtain ⟨M,η,hM,hη,HY⟩:=hY δ hδ
    have hDecay : Tendsto (fun T : ℝ=>2*W*M*(Real.sqrt T*Real.exp (-η*T))) atTop (𝓝 0) := by
      simpa only [Real.sqrt_eq_rpow,mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) η hη).const_mul (2*W*M)
    filter_upwards [HY,eventually_gt_atTop (0:ℝ),
      hDecay.eventually (eventually_lt_nhds (by linarith : 0<b/2))] with T HT hT hD
    let a := T*k
    let g (t : ℝ) := Real.exp (-a*t^2)
    let m := M*Real.exp (-η*T)
    have ha : 0<a := mul_pos hT hk
    have hGI : Integrable g := integrable_exp_neg_mul_sq ha
    have hGII : IntervalIntegrable g volume (-W) W := hGI.intervalIntegrable
    have hMC : IntervalIntegrable (fun _ : ℝ=>m) volume (-W) W := intervalIntegrable_const
    have hOrd : ∀ t∈Icc (-W) W,Y T t≤δ*g t+m := by
      intro t ht
      simpa only [g,a,m,neg_mul] using (HT t ht).2
    have hCmp := intervalIntegral.integral_mono_on hWW (hI T hT) ((hGII.const_mul δ).add hMC) hOrd
    rw [intervalIntegral.integral_add (hGII.const_mul δ) hMC,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul,show W - -W=2*W by ring] at hCmp
    have hFull : (∫ t in -W..W,g t)≤Real.sqrt (Real.pi/a) := by
      rw [intervalIntegral.integral_of_le hWW,←integral_gaussian a]
      exact setIntegral_le_integral hGI (Eventually.of_forall (fun _=>(Real.exp_pos _).le))
    have hRoot : Real.sqrt T*Real.sqrt (Real.pi/a)=G := by
      rw [←Real.sqrt_mul hT.le]
      unfold G a
      congr 1
      field_simp [hT.ne',hk.ne']
      ring
    have hStep := mul_le_mul_of_nonneg_left
      (hCmp.trans (add_le_add_right (mul_le_mul_of_nonneg_left hFull hδ.le) _))
      (Real.sqrt_nonneg T)
    rw [mul_add,show Real.sqrt T*(δ*Real.sqrt (Real.pi/a))=
      δ*(Real.sqrt T*Real.sqrt (Real.pi/a)) by ring,hRoot,
      show Real.sqrt T*(2*W*m)=2*W*M*(Real.sqrt T*Real.exp (-η*T)) by unfold m; ring] at hStep
    exact hStep.trans_lt (by linarith)

#print axioms pratt_label_depth_vanishing_gaussian_envelope
end
end Pratt
