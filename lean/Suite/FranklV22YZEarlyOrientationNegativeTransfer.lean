import Suite.FranklV22YZEarlyOrientationSourceProof

namespace FranklV22YZEarlyOrientationNegativeTransfer
open Real Set
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer
open FranklV22YZEarlyOrientationSourceProof
open FranklV22YZEarlyOrientationPairMoments (orientationFitPay)
open FranklV22YZEarlyOrientationMomentGuard
open FranklV22YZEarlyOrientationMomentPayment
open FranklV22YZEarlyHingeContrast (actual_law_contrast_bounds lawContrast)
open FranklV22YZEarlyTangent (A0 original_contrast_derivative_bound)
open FranklV22YZEarlyCountCurvature (KL)

noncomputable def contrastCap (q m : ℝ) :=
  max 0 (min (m*(A0 (q*m)-A0 (q*q)))
    (m*q*(q-m)*(-log (1-q^2)/(q*m)^2)))

theorem exact_source_contrast_cap {I : Type*} [Fintype I]
    (q m : ℝ) (w x : I→ℝ) (qI : q∈Ioo (0:ℝ) 1) (m0 : 0<m) (hmq : m≤q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hm : ∑ i,w i*x i=m) (he : ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q) :
    0≤lawContrast q m w x ∧ lawContrast q m w x≤contrastCap q m := by
  obtain ⟨L,U⟩ := actual_law_contrast_bounds q m w x qI hx hw hw1 hm he
  have M := original_contrast_derivative_bound q m m0 hmq qI.2
  rw [pow_two q] at M
  exact ⟨L,(le_min U (U.trans (by simpa only [pow_two] using M))).trans (le_max_right _ _)⟩

/-- The first (unoriented) branch of the official .38880 decoder. -/
theorem exact_plain_lower_from_both_signs {I : Type*} [Fintype I]
    (q m : ℝ) (w x : I→ℝ) (hq : q∈Ioo (0.09:ℝ) 1) (hM : m∈Ioo (0:ℝ) 1) (hmq : m≤q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (he : ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q)
    (F : 0<fitted q m + min 0 (transfer q m)*contrastCap q m) :
    0<literalEarlyLaw q m w x := by
  have Q : q∈Ioo (0:ℝ) 1 := ⟨by linarith [hq.1],hq.2⟩
  have ⟨L,U⟩ := exact_source_contrast_cap q m w x Q hM.1 hmq hx hw hw1 hm he
  have B1 := mul_le_mul_of_nonpos_left U (min_le_left 0 (transfer q m))
  have B2 := mul_le_mul_of_nonneg_right (min_le_right 0 (transfer q m)) L
  have T := actual_early_law_transport q m w x hq hM hmq hx hw hw1 hm he
  exact F.trans_le ((add_le_add_left (B1.trans B2) _).trans T)

theorem exact_original_lower_both_transfer_signs {I J : Type*} [Fintype I] [Fintype J]
    (q m : ℝ) (w x : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ) (BR : ℝ)
    (hm : 0.6112≤m) (hmq : m≤q) (hq : q≤0.8524)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (hx : ∀ i,x i∈Icc 0 1)
    (hmx : ∑ i,w i*x i=m)
    (he : ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q)
    (he30 : (0.30:ℝ)≤∑ i,w i*bitEntropy (x i))
    (hv : ∀ j,0≤v j) (hcell : ∀ j i k,0≤cell j i k)
    (hcell1 : ∀ j,∑ k,∑ i,cell j i k=1)
    (hprod : ∀ i k,∑ j,v j*cell j i k=w i*w k)
    (hR : 0<roi q m sourceA histPrice) (hK : 0≤kOri q m sourceA histPrice)
    (hBR : 0≤BR)
    (F : 0<fitted q m+sourceA*orientationFitPay q m (sourceρ m)-
          c4ori q m sourceA histPrice*(q-m)^2 +
          min 0 (transfer q m-sourceMomentCost q 0.48 (m*(q-m))
            (original_low_up q m (m*bitEntropy q/q)) (kOri q m sourceA histPrice)
            (lOri q m sourceA histPrice))*contrastCap q m) :
    let e := m*bitEntropy q/q
    let ρ := sourceρ m
    let p (i k : I) := x i*x k
    let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
    let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
    let th (j : J) := bh j/(1-ph j)
    let α := ∑ j,v j*((1-ph j)*KL (th j) ρ)
    let g := ∑ j,v j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j))
    let H (a : ℝ) := ∑ j,v j*binEntropy
       (∑ k,∑ i,cell j i k*FranklV22YZEarlyCountSlope.kernel a (x i) (x k))
    let u := ∑ j,w j*(∑ i,w i*bitEntropy (x j*x i))
    0<paperEarlyDelta m e u (0.03*H (1/4)+0.97*H (1/8)) α g+
      0.01746*(bitEntropy m-e)+(∑ i,w i*(0.50*max 0 (0.09-x i)))+0.000072+BR := by
  dsimp only
  have Q : q∈Ioo (0.09:ℝ) 1 := ⟨by linarith,by linarith⟩
  have Q0 : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],Q.2⟩
  have M0 : m∈Ioo (0:ℝ) 1 := ⟨by linarith,hmq.trans_lt Q.2⟩
  have D := exact_source_contrast_cap q m w x Q0 M0.1 hmq hx hw hw1 hmx he
  have E := actual_early_law_transport q m w x Q M0 hmq hx hw hw1 hmx he
  have A := actual_original_lower_orientation_analytic q m sourceA histPrice w x v cell hm hmq hq
    sourceA_nonneg histPrice_pos.le hw hw1 hx hmx he he30 hv hcell hcell1 hprod hR hK
  rw [he] at A
  dsimp only at A
  have H := actual_pooled_coarse_Jensen w x v cell hx hv hcell hcell1 hprod
  dsimp only at H
  let C := sourceMomentCost q 0.48 (m*(q-m)) (original_low_up q m (m*bitEntropy q/q))
    (kOri q m sourceA histPrice) (lOri q m sourceA histPrice)
  let z := lawContrast q m w x
  have T0 := mul_le_mul_of_nonpos_left D.2 (min_le_left 0 (transfer q m-C))
  have T1 := mul_le_mul_of_nonneg_right (min_le_right 0 (transfer q m-C)) D.1
  have T : min 0 (transfer q m-C)*contrastCap q m≤transfer q m*z-C*z := by
    simpa only [sub_mul] using (T0.trans T1)
  change 0<fitted q m+sourceA*orientationFitPay q m (sourceρ m)-
    c4ori q m sourceA histPrice*(q-m)^2+min 0 (transfer q m-C)*contrastCap q m at F
  change _ ≤ _ at A
  change sourceA*orientationFitPay q m (sourceρ m)-c4ori q m sourceA histPrice*(q-m)^2-C*z≤_ at A

  change fitted q m+transfer q m*lawContrast q m w x≤literalEarlyLaw q m w x at E
  dsimp only [C,z] at F A T
  unfold literalEarlyLaw common paperEarlyDelta histPrice at *
  linear_combination E + A + T + H + hBR + F


end FranklV22YZEarlyOrientationNegativeTransfer
#print axioms FranklV22YZEarlyOrientationNegativeTransfer.exact_original_lower_both_transfer_signs
