import Suite.PrattResumeLabelDepthNearSecondMoment
import Suite.PrattResumeLabelDepthCoefficientAtOne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelVarianceLeading (z : ℂ) (g : ℕ→ℝ) (c : ℝ) : ℝ :=
  (prattLabelDepthNearSecondCoeff z z g g).re-
    2*c*(z*prattLabelDepthLeadingCoefficient z (prattLabelDepthGenerating z g)).re+c^2

theorem pratt_label_depth_gamma_at_pos (z : ℂ) (hz : 0<z.re) :
    ContinuousAt Complex.Gamma z ∧ Complex.Gamma z≠0 := by
  have h0 (m : ℕ) : z≠-(m:ℂ) := by
    intro h
    rw [h,Complex.neg_re,Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact ⟨(Complex.differentiableAt_Gamma z h0).continuousAt,Complex.Gamma_ne_zero h0⟩

theorem pratt_labels_depth_variance_coefficient_at_one (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) :
    let C := ∑' q,g q*c q
    prattLabelVarianceLeading 1 g C=0 ∧
      ContinuousWithinAt (fun z=>prattLabelVarianceLeading z g C)
        {z:ℂ|‖z‖≤1 ∧ 7/8≤z.re} 1 := by
  dsimp only
  let S : Set ℂ := {z:ℂ|‖z‖≤1 ∧ 7/8≤z.re}
  let C := ∑' q,g q*c q
  let F (z : ℂ) := prattLabelDepthLeadingCoefficient z (prattLabelDepthGenerating z g)
  have hEq : F 1=(C:ℂ) := pratt_labels_depth_leading_coefficient_at_one H c hTc g hg
  have hGam2 : Complex.Gamma 2=1 := by
    simpa using Complex.Gamma_nat_eq_factorial 1
  have hGam3 : Complex.Gamma 3=2 := by
    simpa using Complex.Gamma_nat_eq_factorial 2
  have hAt : prattLabelDepthNearSecondCoeff 1 1 g g=(C:ℂ)^2 := by
    unfold prattLabelDepthNearSecondCoeff prattLabelDepthNearPairCoeff
    change (1+star (1:ℂ))*((1*star (1:ℂ))*((star (F 1)*F 1)*
       (Complex.Gamma (1+star (1:ℂ))*Complex.Gamma (1+1)/Complex.Gamma (1+star (1:ℂ)+1)))/
       (1+star (1:ℂ)-1*star (1:ℂ)))=_
    rw [hEq]
    norm_num [Complex.star_def,hGam2,hGam3]
    <;> ring
  refine ⟨?_,?_⟩
  · change (prattLabelDepthNearSecondCoeff 1 1 g g).re-2*C*(1*F 1).re+C^2=0
    rw [hAt,hEq,one_mul,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]
    ring
  · change ContinuousWithinAt (fun z=> (prattLabelDepthNearSecondCoeff z z g g).re-
      2*C*(z*F z).re+C^2) S 1
    have h1 : (1:ℂ)∈S := by norm_num [S]
    have hF : ContinuousWithinAt F S 1 :=
      pratt_labels_depth_leading_coefficient_continuous H g hg 1 h1
    have hStar : Continuous (fun z : ℂ=>star z) := continuous_star
    have hFS : ContinuousWithinAt (fun z=>star (F z)) S 1 := hStar.continuousAt.comp_continuousWithinAt hF
    have hS₁ : ContinuousWithinAt (fun z : ℂ=>1+star z) S 1 :=
      continuousWithinAt_const.add hStar.continuousAt.continuousWithinAt
    have hZ₁ : ContinuousWithinAt (fun z : ℂ=>1+z) S 1 := continuousWithinAt_const.add continuousWithinAt_id
    have hSum : ContinuousWithinAt (fun z : ℂ=>1+star z+z) S 1 := hS₁.add continuousWithinAt_id
    have hG₂ := (pratt_label_depth_gamma_at_pos 2 (by norm_num)).1
    have hG₃ := (pratt_label_depth_gamma_at_pos 3 (by norm_num)).1
    have hA : ContinuousWithinAt (fun z : ℂ=>Complex.Gamma (1+star z)) S 1 :=
      hG₂.comp_continuousWithinAt_of_eq hS₁ (by norm_num)
    have hB : ContinuousWithinAt (fun z : ℂ=>Complex.Gamma (1+z)) S 1 :=
      hG₂.comp_continuousWithinAt_of_eq hZ₁ (by norm_num)
    have hD : ContinuousWithinAt (fun z : ℂ=>Complex.Gamma (1+star z+z)) S 1 :=
      hG₃.comp_continuousWithinAt_of_eq hSum (by norm_num)
    have hPair : ContinuousWithinAt (fun z=>prattLabelDepthNearPairCoeff z z g g) S 1 := by
      change ContinuousWithinAt (fun z=> (star (F z)*F z)*
        (Complex.Gamma (1+star z)*Complex.Gamma (1+z)/Complex.Gamma (1+star z+z))) S 1
      exact (hFS.mul hF).mul ((hA.mul hB).div hD (by norm_num [hGam3]))
    have hZStar : ContinuousWithinAt (fun z : ℂ=>z*star z) S 1 :=
      continuousWithinAt_id.mul hStar.continuousAt.continuousWithinAt
    have hZSum : ContinuousWithinAt (fun z : ℂ=>z+star z) S 1 :=
      continuousWithinAt_id.add hStar.continuousAt.continuousWithinAt
    have hCoeff : ContinuousWithinAt (fun z=>prattLabelDepthNearSecondCoeff z z g g) S 1 :=
      hZSum.mul ((hZStar.mul hPair).div (hZSum.sub hZStar) (by norm_num))
    exact ((Complex.continuous_re.continuousAt.comp_continuousWithinAt hCoeff).sub
      (continuousWithinAt_const.mul (Complex.continuous_re.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_id.mul hF)))).add continuousWithinAt_const

#print axioms pratt_label_depth_gamma_at_pos
#print axioms pratt_labels_depth_variance_coefficient_at_one
end
end Pratt
