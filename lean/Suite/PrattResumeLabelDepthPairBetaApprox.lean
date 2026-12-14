import Suite.PrattResumeLabelDepthPairReplaceInner
import Suite.PrattResumeLabelDepthAbelIntegrable
import Suite.PrattResumeLabelDepthAbelError
import Suite.PrattResumeLabelDepthBetaPower
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_depth_pair_beta_approx (u : ℝ) (hu : 0<u) (F G : ℕ→ℂ)
    (z y C D : ℂ) (hz : 0<z.re) (hy : 0<y.re) (M N : ℝ) (hM : 0≤M) (hN : 0≤N)
    (hG : ∀ t∈Icc 0 u,‖star (prattLabelDepthModel G t)-C*(t:ℂ)^z‖≤M)
    (hF : ∀ t∈Icc 0 u,‖prattLabelDepthModel F t-D*(t:ℂ)^y‖≤N) :
    ‖prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊ F G -
      (C*D)*(Complex.Gamma (1+z)*Complex.Gamma (1+y)/Complex.Gamma (1+z+y))*
        (u:ℂ)^(z+y)‖≤
      M*(∑ q∈prattLabelExpPrimeCut u,‖F q/(((q:ℝ):ℂ)-1)‖)+
        ‖C*z‖*(N*u^z.re/z.re) := by
  let K (t : ℝ) := (t:ℂ)^(z-1)
  let Q (t : ℝ) := ((u-t:ℝ):ℂ)^y
  let S (t : ℝ) := prattLabelDepthModel F (u-t)
  let E (t : ℝ) := S t-D*Q t
  let A := prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊ F G
  let Γ := Complex.Gamma (1+z)*Complex.Gamma (1+y)/Complex.Gamma (1+z+y)
  have hMain := pratt_label_depth_pair_replace_inner u hu F G z C hz M hM hG
  have hApprox : ‖∫ t in (0:ℝ)..u,K t*E t‖≤N*u^z.re/z.re := by
    refine pratt_label_depth_abel_error hu hN hz ?_
    intro t ht
    exact hF _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1.le⟩
  have hQI : Continuous Q := (Complex.continuous_ofReal_cpow_const hy).comp (continuous_const.sub continuous_id)
  have hKI : IntervalIntegrable K volume 0 u :=
    intervalIntegral.intervalIntegrable_cpow' (by rw [Complex.sub_re,Complex.one_re]; linarith)
  have hI : IntervalIntegrable (fun t=>K t*(D*Q t)) volume 0 u :=
    hKI.mul_continuousOn (continuous_const.mul hQI).continuousOn
  have hSI : IntervalIntegrable (fun t=>K t*S t) volume 0 u :=
    pratt_label_depth_abel_integrable F u hu z hz
  have hE : (∫ t in (0:ℝ)..u,K t*S t)-(∫ t in (0:ℝ)..u,K t*(D*Q t)) =
      (∫ t in (0:ℝ)..u,K t*E t) := by
    rw [←intervalIntegral.integral_sub hSI hI]
    apply intervalIntegral.integral_congr
    intro t ht
    unfold E
    ring
  have hGamma : (C*z)*(∫ t in (0:ℝ)..u,K t*(D*Q t))=(C*D)*Γ*(u:ℂ)^(z+y) := by
    have he : (∫ t in (0:ℝ)..u,K t*(D*Q t))=D*(∫ t in (0:ℝ)..u,K t*Q t) := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      ring
    have hZ : z*(∫ t in (0:ℝ)..u,K t*Q t)=Γ*(u:ℂ)^(z+y) := by
      simpa only [K,Q,Γ,Complex.ofReal_sub] using pratt_label_depth_beta_power hz hy u hu
    rw [he,show (C*z)*(D*(∫ t in (0:ℝ)..u,K t*Q t))=
      (C*D)*(z*(∫ t in (0:ℝ)..u,K t*Q t)) by ring,hZ]
    ring
  change ‖A-(C*D)*Γ*(u:ℂ)^(z+y)‖≤_
  rw [←hGamma,show A-(C*z)*(∫ t in (0:ℝ)..u,K t*(D*Q t))=
    (A-(C*z)*(∫ t in (0:ℝ)..u,K t*S t))+
      (C*z)*((∫ t in (0:ℝ)..u,K t*S t)-(∫ t in (0:ℝ)..u,K t*(D*Q t))) by ring,hE]
  refine (norm_add_le _ _).trans (add_le_add hMain ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hApprox (norm_nonneg _)

#print axioms pratt_label_depth_pair_beta_approx
end
end Pratt
