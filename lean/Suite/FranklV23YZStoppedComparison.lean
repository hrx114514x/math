import Suite.FranklV23YZStoppedInterior
import Suite.FranklV23YZStoppedMinimizer
namespace FranklV23YZStoppedComparison
open Set Real FranklV23YZStoppedInterior FranklV10MaskedKLDefect
open FranklV23YZStoppedMinimizer hiding fit
theorem fitD_positive (a r θ x : ℝ) (hr : 0 ≤ r) (hθ : 0 < θ)
    (hθr : θ+r=1) (ha : 1 < a*(1-r)) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < fitD a (r/θ) x := by
  have hr1 : r < 1 := by linarith
  have H := ratio_den_pos a r x hr hr1 ha hx
  have ha1 : 1 < a := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 1-r by linarith)
    linarith
  have hax : 0 < a-x := by linarith [hx.2]
  have Eq : θ*(a-x)^2*fitD a (r/θ) x = a^2-r*a*(a-1)-2*a*x+x^2 := by
    unfold fitD
    rw [show 1+r/θ=(θ+r)/θ by field_simp]
    rw [hθr]
    field_simp [hθ.ne',hax.ne']
    ring
  apply pos_of_mul_pos_right (Eq.symm ▸ H) (by positivity : 0 ≤ θ*(a-x)^2)
theorem inverse_point (a b : ℝ) (hb : 0 ≤ b) (ha : 1+b < a)
    (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    fitInv a b hb ha p ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h,he⟩ := fitInv_spec a b hb ha p ⟨hp.1.le,hp.2.le⟩
  refine ⟨lt_of_le_of_ne h.1 ?_,lt_of_le_of_ne h.2 ?_⟩
  · intro hk
    rw [← hk] at he
    simp [fit] at he
    linarith [hp.1]
  · intro hk
    rw [hk] at he
    simp [fit] at he
    linarith [hp.2]
theorem fitted_derivatives (a r θ α β : ℝ) (hr : 0 < r) (hθ : 0 < θ)
    (hθr : θ+r=1) (hβ : 0 < β) (hαβ : β < α) (ha : 1+r/θ<a)
    (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    let I := fitInv a (r/θ) (div_nonneg hr.le hθ.le) ha
    let F := fun q => loss r θ a α β q (I q)
    let S := fun q => θ*(log (θ*q/α)-log (θ*(1-q)/β)+log (1-I q)-log (I q))
    let c := a^2-r*a*(a-1)
    HasDerivAt F (S p) p ∧ HasDerivAt S (θ/(p*(1-p))*ratio a (r/θ) c (I p)) p := by
  dsimp only
  let b := r/θ
  let I := fitInv a b (div_nonneg hr.le hθ.le) ha
  let x := I p
  let P := fit a b
  let d := fitD a b x
  let E := fun y : ℝ => θ*(log (θ*P y/α)-log (θ*(1-P y)/β)+log (1-y)-log y)
  have hx : x ∈ Ioo (0:ℝ) 1 := inverse_point a b _ ha p hp
  have hxC : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have hpx : P x = p := (fitInv_spec a b _ ha p ⟨hp.1.le,hp.2.le⟩).2
  have hax : 0 < a-x := by have : 0 ≤ b := div_nonneg hr.le hθ.le; linarith [hx.2]
  have ha' : 1 < a*(1-r) := by
    have H := mul_lt_mul_of_pos_right ha hθ
    have h1 : (1+r/θ)*θ=1 := by rw [add_mul,one_mul,div_mul_cancel₀ _ hθ.ne']; linarith
    rw [h1] at H
    rw [show 1-r=θ by linarith]
    exact H
  have hdp : 0 < d := fitD_positive a r θ x hr.le hθ hθr ha' hxC
  have hP : HasDerivAt P d x := (fit_strict_derivative a b x hax.ne').hasDerivAt
  have hIP : HasDerivAt I d⁻¹ p := by
    have h := fitInv_hasDerivAt a b (div_nonneg hr.le hθ.le) ha x hx hdp.ne'
    change HasDerivAt I d⁻¹ (P x) at h
    rwa [hpx] at h
  have H1 := fitted_loss_derivative r θ a α β x d P hP rfl hr hθ hβ hαβ
    (hpx ▸ hp.1) (hpx ▸ hp.2) hx.1 hx.2 hax
  have H2 := envelope_slope_derivative θ α β x d P hP hθ (hβ.trans hαβ) hβ
    (hpx ▸ hp.1) (hpx ▸ hp.2) hx.1 hx.2
  have hJ : ∀ᶠ q in nhds p, q ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhds hp.1 hp.2
  have hPI : ∀ᶠ q in nhds p, P (I q) = q := hJ.mono (fun q hq =>
    (fitInv_spec a b _ ha q ⟨hq.1.le,hq.2.le⟩).2)
  have Eeq : E x = θ*(log (θ*p/α)-log (θ*(1-p)/β)+log (1-x)-log x) := by unfold E; rw [hpx]
  constructor
  · have h := H1.comp p hIP
    change HasDerivAt (fun q => loss r θ a α β (P (I q)) (I q)) _ p at h
    have hcoef : (θ*d*(log (θ*P x/α)-log (θ*(1-P x)/β)+log (1-x)-log x))*d⁻¹ = E x := by
      unfold E
      field_simp [hdp.ne']
      ring
    rw [hcoef,Eeq] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hPI] with q hq
    rw [hq]
  · have h := H2.comp p hIP
    have hc : θ*(d/(P x*(1-P x))-1/(x*(1-x)))*d⁻¹ =
        θ/(p*(1-p))*ratio a b (a^2-r*a*(a-1)) x := by
      have hden := ratio_den_pos a r x hr.le (by linarith) ha' hxC
      have hrb : b/(1+b)=r := by
        unfold b
        have H : 1+r/θ ≠ 0 := by positivity
        apply (div_eq_iff H).2
        field_simp [hθ.ne']
        linear_combination hθr
      have H := curvature_algebra a b x hax.ne' (by positivity) hx.1.ne' (sub_pos.mpr hx.2).ne' hdp.ne'
        (by rw [hrb]; convert hden.ne' using 1 <;> ring)
      rw [hrb] at H
      change 1-P x*(1-P x)/(x*(1-x)*d)=_ at H
      rw [hpx] at H ⊢
      unfold ratio
      have HX : (a-x)^2-r*a*(a-1)=a^2-r*a*(a-1)-2*a*x+x^2 := by ring
      rw [← HX,← H]
      field_simp [hdp.ne',hp.1.ne',(sub_pos.mpr hp.2).ne',hx.1.ne',(sub_pos.mpr hx.2).ne']
      <;> ring
    rw [hc] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hPI] with q hq
    change θ*(log (θ*q/α)-log (θ*(1-q)/β)+log (1-I q)-log (I q)) = E (I q)
    unfold E
    rw [hq]
theorem fitInv_left (a b : ℝ) (hb : 0 ≤ b) (ha : 1+b<a) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) :
    fitInv a b hb ha (fit a b x)=x := by
  obtain ⟨hm,h0,h1⟩ := FranklV22YZStoppedGeometry.stopped_map_strict hb ha
  change StrictMonoOn (fit a b) (Icc (0:ℝ) 1) at hm
  change fit a b 0=0 at h0
  change fit a b 1=1 at h1
  have hp : fit a b x ∈ Icc (0:ℝ) 1 :=
    ⟨by simpa only [h0] using hm.monotoneOn (show (0:ℝ) ∈ Icc 0 1 by norm_num) hx hx.1,
     by simpa only [h1] using hm.monotoneOn hx (show (1:ℝ) ∈ Icc 0 1 by norm_num) hx.2⟩
  obtain ⟨hs,he⟩ := fitInv_spec a b hb ha _ hp
  exact hm.injOn hs hx he
theorem global_fitted_comparison (a r θ α β m c x₀ : ℝ)
    (hr : 0 < r) (hθ : 0 < θ) (hθr : θ+r=1)
    (hβ : 0 < β) (hαβ : β < α) (ha : 1+r/θ<a) (hc : 0 < c)
    (hm : m ∈ Ioo (0:ℝ) 1) (hx₀ : x₀ ∈ Ioo (0:ℝ) 1)
    (hfit : fit a (r/θ) x₀ = m)
    (hz₀ : (α-β)*(a-x₀)=r) (hz₁ : α*x₀=θ*m) (hz₂ : β*(1-x₀)=θ*(1-m))
    (h0 : θ*c*bernKL m 0 ≤ loss r θ a α β 0 0)
    (h1 : θ*c*bernKL m 1 ≤ loss r θ a α β 1 1) :
    ∀ p ∈ Icc (0:ℝ) 1, θ*c*bernKL m p ≤
      loss r θ a α β p (fitInv a (r/θ) (div_nonneg hr.le hθ.le) ha p) := by
  let b := r/θ
  have hb : 0 < b := div_pos hr hθ
  let I := fitInv a b hb.le ha
  let F := fun q => loss r θ a α β q (I q)
  let S := fun q => θ*(log (θ*q/α)-log (θ*(1-q)/β)+log (1-I q)-log (I q))
  let A := a^2-r*a*(a-1)
  let R := fun q => ratio a b A (I q)
  let G := fun q => F q - θ*c*bernKL m q
  let G' := fun q => S q - θ*c*bernKL' m q
  let G'' := fun q => θ/(q*(1-q))*(R q-c)
  have J := FranklV22YZStoppedGeometry.stopped_map_strict hb.le ha
  have hmFit : StrictMonoOn (fit a b) (Icc (0:ℝ) 1) := J.1
  have Iz : I 0 = 0 := by simpa [I,fit] using fitInv_left a b hb.le ha 0 (by norm_num)
  have Io : I 1 = 1 := by simpa [I,fit] using fitInv_left a b hb.le ha 1 (by norm_num)
  have Im : I m = x₀ := by
    have hf := fitInv_left a b hb.le ha x₀ ⟨hx₀.1.le,hx₀.2.le⟩
    change I (fit a b x₀)=x₀ at hf
    rwa [hfit] at hf
  have Isp (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : I q ∈ Icc (0:ℝ) 1 ∧ fit a b (I q)=q :=
    fitInv_spec a b hb.le ha q hq
  have hI : ContinuousOn I (Icc (0:ℝ) 1) := fitInv_continuousOn a b hb.le ha
  have hI' : StrictMonoOn I (Icc (0:ℝ) 1) := by
    intro u hu v hv huv
    by_contra! h
    have H := hmFit.monotoneOn (Isp v hv).1 (Isp u hu).1 h
    rw [(Isp v hv).2,(Isp u hu).2] at H
    linarith
  have ha' : 1 < a*(1-r) := by
    have H := mul_lt_mul_of_pos_right ha hθ
    have h1 : (1+r/θ)*θ=1 := by rw [add_mul,one_mul,div_mul_cancel₀ _ hθ.ne']; linarith
    rw [h1] at H
    rw [show 1-r=θ by linarith]
    exact H
  obtain ⟨q,hq,hrc,hri,hrd,hr0,hr1⟩ := source_ratio_peak a b r hb hr.le (by linarith) ha'
  let v := fit a b q
  have hv : v ∈ Ioo (0:ℝ) 1 := by
    have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2.le⟩
    have hLo := hmFit (show (0:ℝ) ∈ Icc 0 1 by norm_num) hq' hq.1
    have hHi := hmFit hq' (show (1:ℝ) ∈ Icc 0 1 by norm_num) hq.2
    exact ⟨by simpa [v,fit] using hLo, by simpa [v,fit] using hHi⟩
  have Iv : I v = q := fitInv_left a b hb.le ha q ⟨hq.1.le,hq.2.le⟩
  have hR : ContinuousOn R (Icc (0:ℝ) 1) := hrc.comp hI (fun u hu => (Isp u hu).1)
  have hinc : StrictMonoOn R (Icc 0 v) := by
    intro u hu w hw huw
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans hv.2.le⟩
    have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hw.1,hw.2.trans hv.2.le⟩
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2.le⟩
    have U := hI'.monotoneOn hu' hv' hu.2
    have W := hI'.monotoneOn hw' hv' hw.2
    rw [Iv] at U W
    exact hri ⟨(Isp u hu').1.1,U⟩ ⟨(Isp w hw').1.1,W⟩ (hI' hu' hw' huw)
  have hdec : StrictAntiOn R (Icc v 1) := by
    intro u hu w hw huw
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hv.1.le.trans hu.1,hu.2⟩
    have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hv.1.le.trans hw.1,hw.2⟩
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2.le⟩
    have U := hI'.monotoneOn hv' hu' hu.1
    have W := hI'.monotoneOn hv' hw' hw.1
    rw [Iv] at U W
    exact hrd ⟨U,(Isp u hu').1.2⟩ ⟨W,(Isp w hw').1.2⟩ (hI' hu' hw' huw)
  have hF : ContinuousOn F (Icc (0:ℝ) 1) := by
    have H := (fitted_loss_continuousOn r θ a α β hr hθ hβ hαβ ha).comp hI (fun u hu => (Isp u hu).1)
    apply H.congr
    intro z hz
    change loss r θ a α β z (I z) = loss r θ a α β (fit a b (I z)) (I z)
    rw [(Isp z hz).2]
  have hK : Continuous (bernKL m) := by
    unfold bernKL FranklV10MaskedConstants.bitEntropy
    have hh := FranklV10Coupling.entropyTerm_continuous
    exact ((hh.add (hh.comp (continuous_const.sub continuous_id))).neg.sub
      (continuous_id.mul continuous_const)).sub ((continuous_const.sub continuous_id).mul continuous_const)
  have hG : ContinuousOn G (Icc (0:ℝ) 1) := hF.sub ((continuous_const.mul hK).continuousOn)
  have hDer (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
      HasDerivAt G (G' z) z ∧ HasDerivAt G' (G'' z) z := by
    obtain ⟨D,DD⟩ := fitted_derivatives a r θ α β hr hθ hθr hβ hαβ ha z hz
    refine ⟨D.sub ((bernKL_derivative hz.1 hz.2).const_mul (θ*c)),?_⟩
    have T := DD.sub ((bernKL_prime_derivative (s := m) hz.1 hz.2).const_mul (θ*c))
    convert T using 1
    unfold G'' R
    ring
  have hm0 : G m = 0 := by
    unfold G F
    rw [Im]
    unfold loss term bernKL FranklV10MaskedConstants.bitEntropy FranklV10Coupling.entropyTerm
    rw [hz₀,hz₁,hz₂,div_self hr.ne',div_self (mul_pos hθ hm.1).ne',
      div_self (mul_pos hθ (sub_pos.mpr hm.2)).ne',log_one]
    ring
  have hm' : G' m = 0 := by
    have hA := (hβ.trans hαβ).ne'
    have hz₁' : θ*m/α=x₀ := (div_eq_iff hA).2 (by linarith only [hz₁,show x₀*α=α*x₀ by ring])
    have hz₂' : θ*(1-m)/β=1-x₀ := (div_eq_iff hβ.ne').2 (by linarith only [hz₂,show (1-x₀)*β=β*(1-x₀) by ring])
    unfold G' S bernKL' FranklV10MaskedCurvature.entropySlope
    rw [Im,hz₁',hz₂']
    ring
  have hstation : HasDerivAt G 0 m := by simpa only [hm'] using (hDer m hm).1
  have hR0 : R 0 < c := by unfold R; rw [Iz]; exact hr0.trans_lt hc
  have hR1 : R 1 < c := by unfold R; rw [Io]; exact hr1.trans_lt hc
  have hG0 : 0 ≤ G 0 := by unfold G F; rw [Iz]; exact sub_nonneg.mpr h0
  have hG1 : 0 ≤ G 1 := by unfold G F; rw [Io]; exact sub_nonneg.mpr h1
  intro p hp
  apply sub_nonneg.mp
  exact comparison_from_peak G G' G'' R v m c hv hm hG hR hinc hdec hR0 hR1 hG0 hG1 hm0 hstation
    (fun z hz => (hDer z hz).1) (fun z hz => (hDer z hz).2)
    (fun z hz hz' => mul_neg_of_pos_of_neg (div_pos hθ (mul_pos hz.1 (sub_pos.mpr hz.2))) (sub_neg.mpr hz'))
    (fun z hz hz' => mul_nonneg (div_pos hθ (mul_pos hz.1 (sub_pos.mpr hz.2))).le (sub_nonneg.mpr hz'))
    p hp
end FranklV23YZStoppedComparison
#print axioms FranklV23YZStoppedComparison.fitted_derivatives
#print axioms FranklV23YZStoppedComparison.global_fitted_comparison
