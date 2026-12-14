import Suite.FranklV22YZEarlyLowerNumericalFidelity

namespace FranklV22YZEarlyLowerCriticalTile
open Real Set
open scoped BigOperators
open FranklV22YZEarlyOrientationTile
open FranklV22YZEarlyOrientationSourceProof
open FranklV22YZEarlyLowerOrientationLayout
open FranklV22YZEarlyLowerNumericalFidelity
open FranklV22YZEarlyRawTransfer
open FranklV22YZEarlyOrientationVariational
open FranklV22YZEarlyOrientationPairMoments
open FranklV22YZEarlyOrientationMomentGuard
open FranklV22YZEarlyOrientationMomentPayment
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22ShiftEntropyConcave (h)
open FranklV10MaskedConstants (bitEntropy)

set_option maxRecDepth 5000

private theorem be_eq_h (z : ℝ) : bitEntropy z=h z := by
  rw [bitEntropy_eq_bin,FranklV22ShiftLateScalar.h_eq_bin]

theorem actual_062254_original_lower_record {I J : Type*} [Fintype I] [Fintype J]
    (q m : ℝ) (w x : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ) (BR : ℝ)
    (Q : FranklV22YZIntervals.Holds rateBox q) (M : FranklV22YZIntervals.Holds meanBox m)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (hx : ∀ i,x i∈Icc 0 1)
    (hmx : ∑ i,w i*x i=m)
    (he : ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q)
    (hv : ∀ j,0≤v j) (hcell : ∀ j i k,0≤cell j i k)
    (hcell1 : ∀ j,∑ k,∑ i,cell j i k=1)
    (hprod : ∀ i k,∑ j,v j*cell j i k=w i*w k)
    (hBR : 0≤BR) :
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
  have R := actual_062254_early_orientation_tile q m Q M
  have Q' : (0.622539999:ℝ)≤q ∧ q≤0.622540001 := by
    exact ⟨by convert Q.1 using 1 <;> norm_num [rateBox],
      by convert Q.2 using 1 <;> norm_num [rateBox]⟩
  have M' : (0.6112:ℝ)≤m ∧ m≤0.611200001 := by
    exact ⟨by convert M.1 using 1 <;> norm_num [meanBox],
      by convert M.2 using 1 <;> norm_num [meanBox]⟩
  clear Q M
  have hmq : m≤q := by linarith [Q'.1,M'.2]
  have hq : q∈Ioo (0.09:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have W := orientation_checker_semantic_fidelity q m M'.1 hmq hq R.2.2.2.2.2.2
  have T : (recordOutputs q m).2.2.2.2.2.1=m*bitEntropy q/q := by
    rw [exact_record_arithmetic]
    change (m/q)*h q = _
    rw [be_eq_h]
    ring
  have e30 : (0.30:ℝ)≤∑ i,w i*bitEntropy (x i) := by
    rw [he,←T]
    exact R.2.2.2.2.2.1.le
  apply original_lower_analytic_to_record q m w x v cell BR M'.1 hmq
    (by linarith [Q'.2]) hw hw1 hx hmx he e30 hv hcell hcell1 hprod
  · rw [←W.2.2.1]
    exact (by norm_num : (0:ℝ)<8.38).trans R.2.2.1
  · rw [←W.2.2.2]
    exact (by norm_num : (0:ℝ)≤1.63).trans R.2.2.2.1.le
  · exact hBR
  · rw [←W.1]
    exact (by norm_num : (0:ℝ)<0.000001).trans R.1
  · have X : 0≤(recordOutputs q m).2.1 := (by norm_num : (0:ℝ)≤0.895).trans R.2.1.le
    rw [W.2.1] at X
    exact sub_nonneg.mp X

end FranklV22YZEarlyLowerCriticalTile
#print axioms FranklV22YZEarlyLowerCriticalTile.actual_062254_original_lower_record
