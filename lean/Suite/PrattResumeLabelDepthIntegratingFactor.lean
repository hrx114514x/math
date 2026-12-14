import Suite.PrattResumeLabelDepthRightCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelDepthFactor (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (z*(Real.log u:ℂ))

def prattLabelDepthError (z : ℂ) (F : ℕ→ℂ) (u : ℝ) : ℂ :=
  prattLabelDepthMean F u-z*prattLabelDepthPrimitive F u/(u:ℂ)

theorem pratt_label_depth_factor_derivative (z : ℂ) (u : ℝ) (hu : 0<u) :
    HasDerivAt (prattLabelDepthFactor z) (prattLabelDepthFactor z u*z/(u:ℂ)) u := by
  have H := (((Real.hasDerivAt_log hu.ne').ofReal_comp).const_mul z).cexp
  convert H using 1
  unfold prattLabelDepthFactor
  push_cast
  ring

theorem pratt_label_depth_integrating_factor_formula (F : ℕ→ℂ) (B : ℝ) (hB : 0<B)
    (hF : ∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) (z : ℂ) (u : ℝ) (hu : 1≤u) :
    prattLabelDepthPrimitive F u=prattLabelDepthFactor z u*
      (prattLabelDepthPrimitive F 1+
        ∫ t in (1:ℝ)..u,prattLabelDepthFactor (-z) t*prattLabelDepthError z F t) := by
  let A := prattLabelDepthPrimitive F
  let W := prattLabelDepthFactor (-z)
  let E := prattLabelDepthError z F
  have hu₀ : 0<u := by linarith
  have hR' (t : ℝ) : HasDerivWithinAt (fun s=>W s*A s) (W t*E t) (Ioi t) t ∨ t<1 := by
    by_cases ht : 1≤t
    · left
      have ht₀ : 0<t := by linarith
      have HW := (pratt_label_depth_factor_derivative (-z) t ht₀).hasDerivWithinAt (s:=Ioi t)
      have HA := pratt_label_depth_primitive_right_derivative F B hB hF t ht₀.le
      convert HW.mul HA using 1
      unfold E prattLabelDepthError W
      ring
    · exact Or.inr (lt_of_not_ge ht)
  have hA : ContinuousOn A (Icc 1 u) := by
    let G := prattLabelDepthMean F
    have hInt := pratt_label_depth_mean_interval_integrable F B hB hF 0 u le_rfl hu₀.le
    have hc : ContinuousOn (fun t=>∫ y in (0:ℝ)..t,G y) (Icc 1 u) := by
      have hJ : IntegrableOn G (uIcc (0:ℝ) u) volume := by
        rw [uIcc_of_le hu₀.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu₀.le).mp hInt
      apply (intervalIntegral.continuousOn_primitive_interval hJ).mono
      intro t ht
      rw [uIcc_of_le hu₀.le]
      exact ⟨by linarith [ht.1],ht.2⟩
    apply hc.congr
    intro t ht
    exact pratt_label_depth_primitive_exact F B hB hF t (by linarith [ht.1])
  have hW : ContinuousOn W (Icc 1 u) := by
    intro t ht
    exact (pratt_label_depth_factor_derivative (-z) t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hEI : IntervalIntegrable (fun t=>W t*E t) volume 1 u := by
    have hCont : ContinuousOn (fun t=>z*A t/(t:ℂ)) (Icc 1 u) := by
      exact ((continuousOn_const.mul hA).div Complex.continuous_ofReal.continuousOn
        (fun t ht=>Complex.ofReal_ne_zero.mpr (by linarith [ht.1])))
    have hInt := pratt_label_depth_mean_interval_integrable F B hB hF 1 u (by norm_num) hu₀.le
    have hDif : IntervalIntegrable E volume 1 u := hInt.sub (hCont.intervalIntegrable_of_Icc hu)
    exact hDif.continuousOn_mul (by simpa only [uIcc_of_le hu] using hW)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu (hW.mul hA)
    (fun t ht=>(hR' t).resolve_right (not_lt_of_ge ht.1.le)) hEI
  have hOne : W 1=1 := by unfold W prattLabelDepthFactor; simp
  have hInv : prattLabelDepthFactor z u*W u=1 := by
    unfold W prattLabelDepthFactor
    rw [←Complex.exp_add,show z*(Real.log u:ℂ)+(-z)*(Real.log u:ℂ)=0 by ring,Complex.exp_zero]
  change A u=prattLabelDepthFactor z u*(A 1+∫ t in (1:ℝ)..u,W t*E t)
  change (∫ t in (1:ℝ)..u,W t*E t)=W u*A u-W 1*A 1 at hInt
  rw [hInt,hOne,one_mul,show A 1+(W u*A u-A 1)=W u*A u by ring,←mul_assoc,hInv,one_mul]

#print axioms pratt_label_depth_factor_derivative
#print axioms pratt_label_depth_integrating_factor_formula
end
end Pratt
