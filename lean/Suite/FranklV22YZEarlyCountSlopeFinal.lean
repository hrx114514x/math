import Suite.FranklV22YZEarlyCountSlope
import Suite.FranklV22YZEarlyHingeContrast

namespace FranklV22YZEarlyCountSlopeFinal
open Real Set
open scoped BigOperators
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyCountCurvature (mixedTangent mixedC)
open FranklV22YZEarlyCountSlope

theorem true_fitted_pool_expansion (q m : ℝ) :
    (1-m/q)*fitH q m 0+(m/q)*fitH q m q =
      (m/q)^2*poolH q q+2*(m/q)*(1-m/q)*poolH q 0 := by
  have H0 : poolH 0 0=0 := by norm_num [poolH,kernel]
  unfold fitH
  rw [H0,poolH_comm 0 q]
  ring

theorem actual_B5_raw_count_without_assumptions {ι : Type*} [Fintype ι]
    (q m : ℝ) (w x : ι→ℝ)
    (hq : q∈Ioo (0:ℝ) 1) (hM : m∈Ioo (0:ℝ) 1) (hmq : m≤q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (hfit : (∑ i,w i*FranklV10MaskedConstants.bitEntropy (x i))=
       m*FranklV10MaskedConstants.bitEntropy q/q) :
    let C := 2*(mixedTangent q 0+m*(mixedTangent q 1-mixedTangent q 0))-
      mixedC q*max 0 (m*(1-m)-(FranklV10MaskedConstants.bitEntropy m-
        m*FranklV10MaskedConstants.bitEntropy q/q)/2)
    (m/q)^2*poolH q q+2*(m/q)*(1-m/q)*poolH q 0 - C*excess q m w x
      ≤ ∑ j,w j*(∑ i,w i*poolH (x i) (x j)) := by
  have D := (FranklV22YZEarlyHingeContrast.actual_law_contrast_bounds q m w x hq hx hw hw1 hm hfit).1
  have R (i : ι) : w i*x i*A0 (x i)=w i*FranklV10MaskedConstants.bitEntropy (x i) := by
    unfold A0
    by_cases z : x i=0
    · simp [z,FranklV10MaskedConstants.bitEntropy,FranklV10Coupling.entropyTerm]
    · field_simp <;> ring
  have he : ∑ i,w i*x i*A0 (x i)=m*A0 q := by
    simp_rw [R]
    simpa [A0,mul_div_assoc] using hfit
  have J := actual_B5_mixed_count_transport q m w x hq hM hmq hx hw hw1 hm he hfit D
  dsimp only at J ⊢
  rw [true_fitted_pool_expansion] at J
  exact J

end FranklV22YZEarlyCountSlopeFinal
#print axioms FranklV22YZEarlyCountSlopeFinal.actual_B5_raw_count_without_assumptions
