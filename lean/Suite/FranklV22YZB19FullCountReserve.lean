import Suite.FranklV22YZB19ActualCalibrationWindow

namespace FranklV22YZB19FullCountReserve
open Real Set Finset
open FranklV22YZLateB18CountInterface (avg edge original_count_remainder_from_fibre_support)
open FranklV22YZB18CalibratedCountEndpoints (ellAt actual_calibrated_count_endpoint_receipt)
open FranklV22YZB18ActualCountEnvelope (φ actual_B10_nondegenerate_count_receipt)
open FranklV22YZB18LiteralIdentity (W M)
open FranklV22YZB18SlopePrice (Da actual_B10_count_reserve_after_slope_loss)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZLateS30LiteralPrefix (commonLaw commonMass common_law_exact_factor)

theorem actual_original_calibrated_count_reserve_given_Jensen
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
    let G := fun j=>avg (a j) (fun i=>KL (p i) (b j))
    let ell := ellAt m q
    avg law (fun i=>φ ell (p i)) ≤ avg w (fun j=>φ ell (b j)) →
    ∃ τ : J→ℝ, (∀ j,τ j∈Icc (edge (b j)) (1-b j) ∧ W ell (b j) (τ j)=φ ell (b j)) ∧
      8.14*avg w G+2*Da*avg w (fun j=>(t j-τ j)^2/(1-b j)) ≤
      M*avg w G+(avg w (fun j=>W ell (b j) (t j))-avg law (fun i=>φ ell (p i))) := by
  classical
  dsimp only
  intro Jensen
  let a := commonLaw law receipt defaultPair
  let w := commonMass law receipt
  let p := fun i=>x i*y i
  let b := fun j=>avg (a j) p
  let t := fun j=>avg (a j) (fun i=>x i+y i-2*p i)
  let G := fun j=>avg (a j) (fun i=>KL (p i) (b j))
  let ell := ellAt m q
  have L : 0.58≤ell := (FranklV22YZB19ActualCalibrationWindow.original_B19_calibration_window MM Q).1.le
  obtain ⟨W0,W1,A0,A1,F0,F1⟩ := common_law_exact_factor law receipt defaultPair A N
  have P (i : I) : p i∈Icc (0:ℝ) 1 := ⟨mul_nonneg (X i).1 (Y i).1,
    (mul_le_mul_of_nonneg_left (Y i).2 (X i).1).trans (by simpa using (X i).2)⟩
  have B (j : J) : b j∈Icc (0:ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (A0 j i) (P i).1),?_⟩
    have H : b j≤avg (a j) (fun _=> (1:ℝ)) := Finset.sum_le_sum (fun i _=>
      mul_le_mul_of_nonneg_left (P i).2 (A0 j i))
    rw [FranklV22YZB18EntropyTowers.avg_const,A1 j,mul_one] at H
    exact H
  have GG (j : J) : 0≤G j := by
    have E := (FranklV22YZB18PhysicalDisplacement.actual_count_receipt_displacement law receipt defaultPair j x y A N X Y).1
    apply Finset.sum_nonneg
    intro i _
    rcases (A0 j i).eq_or_lt with H|H
    · change 0≤a j i*KL (p i) (b j)
      change 0=a j i at H
      simp [←H]
    · exact mul_nonneg H.le
        (FranklV22YZLateS30RawPayments.supported_binary_KL_nonnegative (P i) (B j) (E i H))
  have each (j : J) : ∃ τ∈Icc (edge (b j)) (1-b j), W ell (b j) τ=φ ell (b j) ∧
      -(0.565:ℝ)*G j+2*Da*((t j-τ)^2/(1-b j))≤W ell (b j) (t j)-φ ell (b j) := by
    rcases (B j).1.eq_or_lt with h0|h0
    · obtain ⟨G0,τ,T,V,F⟩ := actual_calibrated_count_endpoint_receipt law receipt defaultPair j x y A N X Y m q
        ⟨by linarith [MM.1],by linarith [MM.2]⟩ ⟨by linarith [Q.1],by linarith [Q.2]⟩
        (Or.inl h0.symm)
      use τ,T,V
      change G j=0 at G0
      simpa only [G0,mul_zero,zero_add] using F
    · rcases (B j).2.eq_or_lt with h1|h1
      · obtain ⟨G0,τ,T,V,F⟩ := actual_calibrated_count_endpoint_receipt law receipt defaultPair j x y A N X Y m q
          ⟨by linarith [MM.1],by linarith [MM.2]⟩ ⟨by linarith [Q.1],by linarith [Q.2]⟩
          (Or.inr h1)
        use τ,T,V
        change G j=0 at G0
        simpa only [G0,mul_zero,zero_add] using F
      · exact actual_B10_nondegenerate_count_receipt law receipt defaultPair j x y A N X Y ell L ⟨h0,h1⟩
  choose τ hτ Vτ Fτ using each
  use τ
  refine ⟨fun j=>⟨hτ j,Vτ j⟩,?_⟩
  -- The generic finite summation needs the fine integral as a scalar; put it in
  -- a constant function on the normalized deterministic receipt law.
  have E0 : avg w (fun _=>avg law (fun i=>φ ell (p i)))=avg law (fun i=>φ ell (p i)) := by
    rw [FranklV22YZB18EntropyTowers.avg_const,W1,one_mul]
  have K := original_count_remainder_from_fibre_support w
    (fun j=>W ell (b j) (t j)) (fun j=>φ ell (b j)) (fun _=>avg law (fun i=>φ ell (p i)))
    G (fun j=>(t j-τ j)^2/(1-b j)) M Da W0 GG
    actual_B10_count_reserve_after_slope_loss.le Fτ (by rw [E0]; exact Jensen)
  rw [E0] at K
  exact K

end FranklV22YZB19FullCountReserve
#print axioms FranklV22YZB19FullCountReserve.actual_original_calibrated_count_reserve_given_Jensen

