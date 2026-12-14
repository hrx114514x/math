import Suite.PrattResumeMertensGammaLogMoment
import Suite.PrattResumeMertensRealEuler
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Pratt
open Filter Set MeasureTheory
open scoped Topology Classical
noncomputable section

/-- Exact identification of the Euler product constant by Abel
smoothing. Zeta's true residue and the Gamma log moment are the two
independently proved analytic inputs. -/
theorem pratt_mertens_product_limit_exp_gamma :
    Tendsto (fun t : ℝ=>prattProfileEulerProduct ⌊Real.exp t⌋₊/t) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  obtain ⟨B,hB,hP⟩:=pratt_mertens_euler_product_positive_limit
  obtain ⟨B',hB',hErr'⟩:=pratt_mertens_prime_reciprocal_limit
  have eqB : B'=B := tendsto_nhds_unique hB' hB
  rw [eqB] at hErr'
  obtain ⟨hRes,hInt⟩:=pratt_mertens_abel_residual_limit_and_integrability B hB hErr'
    (integrableOn_exp_neg_Ioi 0) integral_exp_neg_Ioi_zero pratt_gamma_exponential_log_integrable
  have hTilt := pratt_mertens_tilt_correction_sum_limit
  have A := hRes.add hTilt
  have V := pratt_mertens_log_euler_plus_log_limit_real.add_const Real.eulerMascheroniConstant
  rw [zero_add] at V
  have E : (fun s : ℝ=>
      (∫ u : ℝ in Ioi 0,Real.exp (-u)*prattMertensReciprocalResidual (u/s))+
      ∑' p : ℕ,prattMertensTiltCorrection s p) =ᶠ[𝓝[>] 0]
        fun s=>prattMertensLogEuler s+Real.log s+Real.eulerMascheroniConstant := by
    filter_upwards [hInt,eventually_mem_nhdsWithin] with s hF hs
    change 0<s at hs
    let F (u : ℝ) := Real.exp (-u)*prattMertensReciprocalResidual (u/s)
    let G (u : ℝ) := Real.exp (-u)*prattMertensPrimeReciprocal (u/s)
    let L (u : ℝ) := Real.log u*Real.exp (-u)
    let c (u : ℝ) := Real.exp (-u)*Real.log s
    have iL : IntegrableOn L (Ioi 0) := pratt_gamma_exponential_log_integrable
    have ic : IntegrableOn c (Ioi 0) := (integrableOn_exp_neg_Ioi 0).mul_const _
    have H : EqOn F (fun u=>G u-L u+c u) (Ioi 0) := by
      intro u hu
      change 0<u at hu
      dsimp [F,G,L,c,prattMertensReciprocalResidual]
      rw [Real.log_div hu.ne' hs.ne']
      ring
    have iG : IntegrableOn G (Ioi 0) := by
      apply (integrableOn_congr_fun (s:=Ioi (0:ℝ)) _ measurableSet_Ioi).mpr
        ((hF.add iL).sub ic)
      intro u hu
      change G u=F u+L u-c u
      rw [H hu]
      ring
    have hR : (∫ u : ℝ in Ioi 0,F u) =
        (∑' p : ℕ,prattMertensAbelPrimeTerm s p)+Real.eulerMascheroniConstant+Real.log s := by
      have D : (∫ u : ℝ in Ioi 0,F u) =
          (∫ u : ℝ in Ioi 0,G u)-(∫ u : ℝ in Ioi 0,L u)+(∫ u : ℝ in Ioi 0,c u) := by
        calc
          _ = ∫ u : ℝ in Ioi 0,(G-L) u+c u := setIntegral_congr_fun measurableSet_Ioi H
          _ = (∫ u : ℝ in Ioi 0,(G-L) u)+(∫ u : ℝ in Ioi 0,c u) := integral_add (iG.sub iL) ic
          _ = _ := congrArg (fun x=>x+(∫ u : ℝ in Ioi 0,c u)) (integral_sub iG iL)
      rw [D]
      rw [show (∫ u : ℝ in Ioi 0,G u)=_ from pratt_mertens_abel_prime_dirichlet s hs
          (integrableOn_exp_neg_Ioi 0) integral_exp_neg_Ioi,
        show (∫ u : ℝ in Ioi 0,L u)=_ from pratt_gamma_exponential_log_moment,
        show (∫ u : ℝ in Ioi 0,c u)=Real.log s by
          change (∫ u : ℝ in Ioi 0,Real.exp (-u)*Real.log s)=_
          rw [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul]]
      ring
    change (∫ u : ℝ in Ioi 0,F u)+(∑' p : ℕ,prattMertensTiltCorrection s p)=_
    rw [hR,pratt_mertens_log_euler_split s hs]
    ring
  have gamma : B+(∑' p : ℕ,prattMertensEulerCorrection p)=Real.eulerMascheroniConstant :=
    tendsto_nhds_unique (A.congr' E) V
  simpa only [gamma] using hP

theorem pratt_mertens_exp_gamma_uniform_inputs (η : ℝ) (hη : 0<η) :
    ∀ᶠ t : ℝ in atTop,
      |prattProfileEulerProduct ⌊Real.exp t⌋₊/t-Real.exp Real.eulerMascheroniConstant|≤η := by
  have H := Metric.tendsto_nhds.mp pratt_mertens_product_limit_exp_gamma η hη
  filter_upwards [H] with t ht
  simpa only [Real.dist_eq] using ht.le

#print axioms pratt_mertens_product_limit_exp_gamma
#print axioms pratt_mertens_exp_gamma_uniform_inputs
end
end Pratt
