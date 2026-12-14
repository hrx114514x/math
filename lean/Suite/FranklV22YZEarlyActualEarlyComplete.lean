import Suite.FranklV22YZEarlyAllCheckedRecord
import Suite.FranklV22YZEarlyLowerContinuousAll128

namespace FranklV22YZEarlyActualEarlyComplete
open Real Set
open scoped BigOperators
open FranklV22YZEarlyLowerCompleteAnalytic FranklV22YZEarlyWeighted FranklV22YZEarlyAllCheckedRecord
open FranklV22YZEarlyLowerContinuousAll128
open FranklV22YZEarlyOrientationSourceProof (sourceρ)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyRawTransfer
open FranklV10MaskedConstants (bitEntropy)
open FranklV23YZStoppedParameters (θ L)
open FranklV22YZForecastReceiver (earlyPhi)
open FranklV22YZStoppedTransfer (stoppedActual stoppedRef stoppedKL)
/-- Full source B.5 early inequality on actual finite laws, including
the original low-rate and high-rate branches. No numeric certificate
is a hypothesis to this endpoint. -/
theorem original_B5_actual_early_forecast
    {I J K M U : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [Fintype U] [Nonempty M]
    (m : ℝ) (w x ξ : I→ℝ) (v f : I→K→ℝ)
    (z : J→ℝ) (cell : J→I→I→ℝ)
    (a : M→ℝ) (cw cq : M→U→ℝ)
    (BR : ℝ)
    (M0 : 0.6112≤m) (he : 0.295≤∑ i,w i*bitEntropy (x i))
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (hz : ∀ j,0≤z j) (hcell : ∀ j i k,0≤cell j i k)
    (hcell1 : ∀ j,∑ k,∑ i,cell j i k=1)
    (hprod : ∀ i k,∑ j,z j*cell j i k=w i*w k)
    (hBR : 0≤BR)
    (hξ : ∀ i,ξ i∈Icc 0 1) (hv : ∀ i j,0≤v i j)
    (hV : ∀ i,∑ j,v i j=1) (hRefine : ∀ i,∑ j,v i j*f i j=x i)
    (ha : ∀ k,0≤a k) (hA : ∑ k,a k=1)
    (hCW : ∀ k j,0≤cw k j) (hCW1 : ∀ k,∑ j,cw k j=1)
    (hCQ : ∀ k j,cq k j∈Icc 0 1)
    (hMean : ∀ k,∑ j,cw k j*cq k j=m)
    (hEntropy : ∀ k,0.295 ≤ ∑ j,cw k j*bitEntropy (cq k j))
    (hSupport : let d := m*(1-m) - ∑ k,a k*((∑ j,cw k j*(cq k j)^2)-m^2)
      ∀ i j,0<stoppedActual θ (x i) j → 0<stoppedRef θ m d (ξ i) j) :
    let H (b : ℝ) := ∑ j,z j*binEntropy
      (∑ k,∑ i,cell j i k*FranklV22YZEarlyCountSlope.kernel b (x i) (x k))
    let e := ∑ i,w i*bitEntropy (x i)
    let u := ∑ j,w j*(∑ i,w i*bitEntropy (x j*x i))
    let d := m*(1-m) - ∑ k,a k*((∑ j,cw k j*(cq k j)^2)-m^2)
    let p (i k : I) := x i*x k
    let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
    let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
    let th (j : J) := bh j/(1-ph j)
    let α := ∑ j,z j*((1-ph j)*KL (th j) (sourceρ m))
    let g := ∑ j,z j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j))
    let Δ := paperEarlyDelta m e u (0.03*H (1/4)+0.97*H (1/8)) α g
    0 < θ*(Δ+BR+0.000072)+L*(∑ i,w i*stoppedKL θ m d (x i) (ξ i))+
      θ*(∑ i,w i*∑ j,v i j*earlyPhi (f i j)) := by
  exact original_B5_actual_forecast_from_lower_certificate
    (fun q m M O R => original_full_early_lower_continuous (q:=q) (m:=m) M O R)
    m w x ξ v f z cell a cw cq BR M0 he hx hw hw1 hm hz hcell hcell1 hprod hBR hξ
    hv hV hRefine ha hA hCW hCW1 hCQ hMean hEntropy hSupport

end FranklV22YZEarlyActualEarlyComplete
#print axioms FranklV22YZEarlyActualEarlyComplete.original_B5_actual_early_forecast
