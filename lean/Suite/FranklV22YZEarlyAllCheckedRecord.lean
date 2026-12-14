import Suite.FranklV22YZEarlyLowerCheckedFullRecord
import Suite.FranklV22YZEarlyFitExistence
import Suite.FranklV22YZEarlyHighRecord
import Suite.FranklV22YZEarlyWeighted

namespace FranklV22YZEarlyAllCheckedRecord
open Real Set
open scoped BigOperators
open FranklV22YZEarlyLowerCompleteAnalytic
open FranklV22YZEarlyLowerCheckedFullRecord
open FranklV22YZEarlyFitExistence
open FranklV22YZEarlyHighRecord
open FranklV22YZEarlyLowerNumericCell
open FranklV22YZEarlyOrientationSourceProof (sourceρ)
open FranklV22YZEarlyOrientationTile (rateBox meanBox)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyRawTransfer
open FranklV22YZIntervals (Holds)
open FranklV10MaskedConstants (bitEntropy)
open FranklV23YZStoppedParameters (θ L official_constants)
open FranklV22YZForecastReceiver (earlyPhi)
open FranklV22YZStoppedTransfer (stoppedActual stoppedRef stoppedKL)

theorem original_B5_all_early_from_lower_certificate
    {I J K M U : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [Fintype U] [Nonempty M]
    (lower_cert : ∀ q m : ℝ, 0.6112≤m → m≤q → q≤0.8524 → ExactCell q m)
    (q m : ℝ) (w x ξ : I→ℝ) (v f : I→K→ℝ)
    (z : J→ℝ) (cell : J→I→I→ℝ)
    (a : M→ℝ) (cw cq : M→U→ℝ)
    (BR : ℝ)
    (M0 : 0.6112≤m) (hmq : m≤q) (Q : q≤0.91324) (he : 0.295≤m*bitEntropy q/q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (hfit : ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q)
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
    let e := m*bitEntropy q/q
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
  by_cases Lw : q≤0.8524
  · exact original_B5_complete_checked_lower_record q m w x ξ v f z cell a cw cq BR M0 hmq Lw
      (lower_cert q m M0 hmq Lw)
      hx hw hw1 hm hfit hz hcell hcell1 hprod hBR hξ hv hV hRefine ha hA hCW hCW1 hCQ hMean hEntropy hSupport
  · let p (i k : I) := x i*x k
    let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
    let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
    let th (j : J) := bh j/(1-ph j)
    let α := ∑ j,z j*((1-ph j)*KL (th j) (sourceρ m))
    let g := ∑ j,z j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j))
    have mI : m∈Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    have I := actual_cell_information_nonnegative x z cell m mI hx hz hcell hcell1
    have qL : (0.8524:ℝ)≤q := (lt_of_not_ge Lw).le
    have mU : m≤(0.91324:ℝ) := hmq.trans Q
    have hQ : Holds ⟨0.8524,0.91324⟩ q := by
      refine ⟨?_,?_⟩
      · convert qL using 1 <;> norm_num
      · convert Q using 1 <;> norm_num
    have hM : Holds ⟨0.6112,0.91324⟩ m := by
      refine ⟨?_,?_⟩
      · convert M0 using 1 <;> norm_num
      · convert mU using 1 <;> norm_num
    exact original_B5_complete_high_early_record q m w x ξ v f z cell a cw cq α g BR hQ hM hmq he
      hx hw hw1 hm hfit hz hcell hcell1 hprod I.1 I.2 hBR hξ hv hV hRefine ha hA hCW hCW1 hCQ hMean hEntropy hSupport

theorem original_B5_actual_forecast_from_lower_certificate
    {I J K M U : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [Fintype U] [Nonempty M]
    (lower_cert : ∀ q m : ℝ, 0.6112≤m → m≤q → q≤0.8524 → ExactCell q m)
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
  obtain ⟨q,hMq,Hq,Fit⟩ := actual_original_early_fit_exists m w x M0 hw hw1 hx hm he
  have ef : 0.295≤m*bitEntropy q/q := by rw [← Fit]; exact he
  have H := original_B5_all_early_from_lower_certificate lower_cert q m w x ξ v f z cell a cw cq BR
    M0 hMq Hq ef hx hw hw1 hm Fit hz hcell hcell1 hprod hBR hξ hv hV hRefine ha hA hCW hCW1 hCQ hMean hEntropy hSupport
  dsimp only at H ⊢
  rwa [←Fit] at H


end FranklV22YZEarlyAllCheckedRecord
#print axioms FranklV22YZEarlyAllCheckedRecord.original_B5_all_early_from_lower_certificate

#print axioms FranklV22YZEarlyAllCheckedRecord.original_B5_actual_forecast_from_lower_certificate
