import Suite.FranklV22YZB19ActualJensen
import Suite.FranklV22YZB19FullCountReserve

namespace FranklV22YZB19PhysicalJensen
open Real Set Finset
open FranklV22YZLateB18CountInterface (avg)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZLateS30LiteralPrefix (commonLaw commonMass common_law_exact_factor)
open FranklV22YZB18CalibratedCountEndpoints (ellAt)

theorem physical_conditional_phi_Jensen {I J : Type*} [Fintype I] [Fintype J]
    (law : I→ℝ) (receipt : I→J) (defaultPair : I) (p : I→ℝ)
    (A : ∀ i,0≤law i) (N : ∑ i,law i=1) (P : ∀ i,p i∈Icc (0:ℝ) 1)
    {ell : ℝ} (L : ell∈Icc (0.58:ℝ) 0.80) :
    avg law (fun i=>φ ell (p i)) ≤
      avg (commonMass law receipt) (fun j=>φ ell (avg (commonLaw law receipt defaultPair j) p)) := by
  obtain ⟨W0,W1,A0,A1,F0,F1⟩ := common_law_exact_factor law receipt defaultPair A N
  have J (j : J) := FranklV22YZB19ActualJensen.actual_B19_same_law_Jensen
    (commonLaw law receipt defaultPair j) p (A0 j) (A1 j) P L
  have Q : avg (commonMass law receipt)
      (fun j=>avg (commonLaw law receipt defaultPair j) (fun i=>φ ell (p i))) =
      avg law (fun i=>φ ell (p i)) := by
    unfold avg
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_mul]
    change (∑ j,FranklV22YZLateS30RawAccount.flatMass (commonMass law receipt)
      (commonLaw law receipt defaultPair) (j,i))*φ ell (p i)=law i*φ ell (p i)
    rw [F1]
  rw [←Q]
  exact Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (J j) (W0 j)

theorem actual_original_calibrated_full_count_reserve
    {I J : Type*} [Fintype I] [Fintype J]
    (law : I→ℝ) (receipt : I→J) (defaultPair : I)
    (x y : I→ℝ) (A : ∀ i,0≤law i) (N : ∑ i,law i=1)
    (X : ∀ i,x i∈Icc (0:ℝ) 1) (Y : ∀ i,y i∈Icc (0:ℝ) 1)
    (m q : ℝ) (MM : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) :
    let a := commonLaw law receipt defaultPair
    let w := commonMass law receipt
    let p := fun i=>x i*y i
    let b := fun j=>avg (a j) p
    let t := fun j=>avg (a j) (fun i=>x i+y i-2*p i)
    let G := fun j=>avg (a j) (fun i=>FranklV22YZEarlyCountCurvature.KL (p i) (b j))
    let ell := ellAt m q
    ∃ τ : J→ℝ, (∀ j,τ j∈Icc (FranklV22YZLateB18CountInterface.edge (b j)) (1-b j) ∧
      FranklV22YZB18LiteralIdentity.W ell (b j) (τ j)=φ ell (b j)) ∧
      8.14*avg w G+2*FranklV22YZB18SlopePrice.Da*avg w (fun j=>(t j-τ j)^2/(1-b j)) ≤
      FranklV22YZB18LiteralIdentity.M*avg w G+
        (avg w (fun j=>FranklV22YZB18LiteralIdentity.W ell (b j) (t j))-avg law (fun i=>φ ell (p i))) := by
  have P (i : I) : x i*y i∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (X i).1 (Y i).1,
      (mul_le_mul_of_nonneg_left (Y i).2 (X i).1).trans (by simpa using (X i).2)⟩
  obtain ⟨L,U⟩ := FranklV22YZB19ActualCalibrationWindow.original_B19_calibration_window MM Q
  exact FranklV22YZB19FullCountReserve.actual_original_calibrated_count_reserve_given_Jensen
    law receipt defaultPair x y A N X Y m q MM Q
    (physical_conditional_phi_Jensen law receipt defaultPair (fun i=>x i*y i) A N P ⟨L.le,U.le⟩)

end FranklV22YZB19PhysicalJensen
#print axioms FranklV22YZB19PhysicalJensen.physical_conditional_phi_Jensen
#print axioms FranklV22YZB19PhysicalJensen.actual_original_calibrated_full_count_reserve

