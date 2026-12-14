import Suite.PrattResumeIteratesSeedAPModelContinuum

namespace Pratt
open Set MeasureTheory Classical
open scoped Interval
noncomputable section
set_option maxHeartbeats 5500000

/-- The exact discrete Abel-model discrepancy against the source
t^{-1}log(t)^{-1}-kernel has one true finite mesh term and one
derivative correction, both explicitly controlled. -/
theorem pratt_seed_AP_model_kernel_approx (p a n : ℕ) (w : ℝ→ℝ)
    (hp : 0<p) (ha : 1≤Real.log (a:ℝ)) (haN : 1<a)
    (hC : ContinuousOn w (Icc (a:ℝ) ((a+n:ℕ):ℝ)))
    (hA : AntitoneOn w (Icc (a:ℝ) ((a+n:ℕ):ℝ)))
    (hW : ∀ x∈Icc (a:ℝ) ((a+n:ℕ):ℝ),0≤w x) :
    let W := ∫ x : ℝ in (a:ℝ)..((a+n:ℕ):ℝ),w x/((p:ℝ)*Real.log x)
    let M := prattEarlyAbelModel (prattEarlyCountModel p) (fun j=>w (j:ℝ)) a n
    0≤W-M ∧ W-M≤
      (w (a:ℝ)-w ((a+n:ℕ):ℝ))/((p:ℝ)*Real.log (a:ℝ))+W/Real.log (a:ℝ) := by
  dsimp only
  let b := ((a+n:ℕ):ℝ)
  let L := Real.log (a:ℝ)
  let f := fun x : ℝ=>w x/((p:ℝ)*Real.log x)
  let d := fun x : ℝ=>(1-(Real.log x)⁻¹)/((p:ℝ)*Real.log x)
  let W := ∫ x : ℝ in (a:ℝ)..b,f x
  let U := ∫ x : ℝ in (a:ℝ)..b,w x*d x
  let M := prattEarlyAbelModel (prattEarlyCountModel p) (fun j=>w (j:ℝ)) a n
  have hAB : (a:ℝ)≤b := by dsimp [b]; exact_mod_cast Nat.le_add_right a n
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have ha1 : (1:ℝ)<a := by exact_mod_cast haN
  have ha0 : (0:ℝ)<a := zero_lt_one.trans ha1
  have hL : 0<L := Real.log_pos ha1
  have hLx (x : ℝ) (hx : x∈Icc (a:ℝ) b) : L≤Real.log x := Real.log_le_log ha0 hx.1
  have hlx0 (x : ℝ) (hx : x∈Icc (a:ℝ) b) : 0<Real.log x := hL.trans_le (hLx x hx)
  have hLogC : ContinuousOn (fun x : ℝ=>Real.log x) (Icc (a:ℝ) b) :=
    continuousOn_id.log (fun x hx=>(ha0.trans_le hx.1).ne')
  have hFC : ContinuousOn f (Icc (a:ℝ) b) :=
    hC.div (continuousOn_const.mul hLogC) (fun x hx=>mul_ne_zero hp0.ne' (hlx0 x hx).ne')
  have hFCI : IntervalIntegrable f volume (a:ℝ) b := (uIcc_of_le hAB ▸ hFC).intervalIntegrable
  have hDC : ContinuousOn d (Icc (a:ℝ) b) :=
    (continuousOn_const.sub (hLogC.inv₀ (fun x hx=>(hlx0 x hx).ne'))).div
      (continuousOn_const.mul hLogC) (fun x hx=>mul_ne_zero hp0.ne' (hlx0 x hx).ne')
  have hDCI : IntervalIntegrable (fun x=>w x*d x) volume (a:ℝ) b :=
    (uIcc_of_le hAB ▸ hC.mul hDC).intervalIntegrable
  have hI : M≤U ∧ U≤M+(w (a:ℝ)-w b)/((p:ℝ)*L) :=
    pratt_seed_AP_model_continuum p a n w hp ha haN hC hA
  have hf (x : ℝ) (hx : x∈Icc (a:ℝ) b) : 0≤f x := div_nonneg (hW x hx)
    (mul_nonneg hp0.le (hlx0 x hx).le)
  have hDiff (x : ℝ) : f x-w x*d x=f x*(Real.log x)⁻¹ := by dsimp [f,d]; ring
  have hDiffI : W-U=
      ∫ x in (a:ℝ)..b,f x-w x*d x := (intervalIntegral.integral_sub hFCI hDCI).symm
  have hD0 : 0≤W-U := by
    rw [hDiffI]
    apply intervalIntegral.integral_nonneg hAB
    intro x hx
    rw [hDiff]
    exact mul_nonneg (hf x hx) (inv_nonneg.mpr (hlx0 x hx).le)
  have hD1 : W-U≤W/L := by
    rw [hDiffI]
    have H := intervalIntegral.integral_mono_on (μ:=volume) hAB (hFCI.sub hDCI)
      (hFCI.div_const L) (f:=fun x=>f x-w x*d x) (g:=fun x=>f x/L) (by
        intro x hx
        change f x-w x*d x≤f x/L
        rw [hDiff,div_eq_mul_inv]
        simpa only [one_div] using mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hL (hLx x hx)) (hf x hx))
    rw [intervalIntegral.integral_div] at H
    exact H
  change 0≤W-M ∧ W-M≤(w (a:ℝ)-w b)/((p:ℝ)*L)+W/L
  exact ⟨by linarith only [hD0,hI.1],by linarith only [hD1,hI.2]⟩

#print axioms pratt_seed_AP_model_kernel_approx
end
end Pratt

