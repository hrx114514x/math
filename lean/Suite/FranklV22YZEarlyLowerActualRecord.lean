import Suite.FranklV22YZEarlyLowerCriticalTile
import Suite.FranklV22YZEarlyWeighted

namespace FranklV22YZEarlyLowerActualRecord
open Real Set
open scoped BigOperators
open FranklV22YZEarlyLowerCriticalTile
open FranklV22YZEarlyOrientationSourceProof (sourceρ)
open FranklV22YZEarlyOrientationTile (rateBox meanBox)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyRawTransfer
open FranklV22YZIntervals (Holds)
open FranklV10MaskedConstants (bitEntropy)
open FranklV23YZStoppedParameters (θ L official_constants)
open FranklV22YZForecastReceiver (earlyPhi)
open FranklV22YZStoppedTransfer (stoppedActual stoppedRef stoppedKL)

theorem original_B5_complete_062254_early_record
    {I J K M U : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [Fintype U] [Nonempty M]
    (q m : ℝ) (w x ξ : I→ℝ) (v f : I→K→ℝ)
    (z : J→ℝ) (cell : J→I→I→ℝ)
    (a : M→ℝ) (cw cq : M→U→ℝ)
    (BR : ℝ)
    (Q : Holds rateBox q) (M0 : Holds meanBox m)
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
  let H (b : ℝ) := ∑ j,z j*binEntropy
      (∑ k,∑ i,cell j i k*FranklV22YZEarlyCountSlope.kernel b (x i) (x k))
  let e := m*bitEntropy q/q
  let u := ∑ j,w j*(∑ i,w i*bitEntropy (x j*x i))
  let p (i k : I) := x i*x k
  let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
  let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
  let th (j : J) := bh j/(1-ph j)
  let α := ∑ j,z j*((1-ph j)*KL (th j) (sourceρ m))
  let g := ∑ j,z j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j))
  let Δ := paperEarlyDelta m e u (0.03*H (1/4)+0.97*H (1/8)) α g
  have M' : m∈Icc (0.6112:ℝ) 1 := by
    have lo : (0.6112:ℝ)≤m := by convert M0.1 using 1 <;> norm_num [meanBox]
    have hi : m≤(0.611200001:ℝ) := by convert M0.2 using 1 <;> norm_num [meanBox]
    exact ⟨lo,by linarith⟩
  have P := actual_062254_original_lower_record q m w x z cell BR Q M0 hw hw1 hx hm hfit hz
    hcell hcell1 hprod hBR
  change 0 < Δ+0.01746*(bitEntropy m-e)+(∑ i,w i*(0.50*max 0 (0.09-x i)))+0.000072+BR at P
  have E := FranklV22YZEarlyWeighted.early_with_actual_copied_variance w x ξ v f a cw cq m Δ BR
    M' hw hw1 hm hx hξ hv hV hRefine ha hA hCW hCW1 hCQ hMean hEntropy hSupport
  have t0 : 0≤bitEntropy m-(∑ i,w i*bitEntropy (x i)) := by
    apply sub_nonneg.mpr
    have C := FranklV10MaskedBase.bit_entropy_concave.le_map_sum (t := Finset.univ) (w := w) (p := x)
      (fun i _=>hw i) hw1 (fun i _=>hx i)
    simpa only [smul_eq_mul,hm] using C
  have θp : 0<θ := lt_trans (by norm_num) official_constants.1
  have P' : 0<Δ+BR+0.000072+0.01746*(bitEntropy m-(∑ i,w i*bitEntropy (x i)))+
      (∑ i,w i*earlyPhi (x i)) := by
    rw [hfit]
    have Hϕ : ∑ i,w i*earlyPhi (x i)=∑ i,w i*(0.50*max 0 (0.09-x i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold earlyPhi
      ring
    rw [Hϕ]
    dsimp [e] at P
    linarith only [P]
  have B := add_pos_of_pos_of_nonneg (mul_pos θp P')
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤0.00054) θp.le) t0)
  exact B.trans_le E

end FranklV22YZEarlyLowerActualRecord
#print axioms FranklV22YZEarlyLowerActualRecord.original_B5_complete_062254_early_record
