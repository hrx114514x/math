import Suite.FranklV22YZEarlyRawTransfer
import Suite.FranklV22YZEarlyOrientationFittedMoments
import Suite.FranklV22YZEarlyOrientationActualPair
import Suite.FranklV22YZEarlyOrientationMomentMove
import Suite.FranklV22YZEarlyOrientationMomentGuard

namespace FranklV22YZEarlyOrientationSourceProof
open Real Set
open scoped BigOperators
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyHingeContrast (lawContrast actual_law_contrast_bounds)
open FranklV22YZEarlyOrientationVariational
open FranklV22YZEarlyOrientationCoarse
open FranklV22YZEarlyOrientationPairMoments
open FranklV22YZEarlyOrientationActualPair
open FranklV22YZEarlyOrientationFittedMoments
open FranklV22YZEarlyOrientationMomentPayment
open FranklV22YZEarlyOrientationMomentMove
open FranklV22YZEarlyOrientationMomentGuard
open FranklV22YZEarlyRawTransfer

noncomputable def sourceρ (m : ℝ) := (1-m)/(1+m)
noncomputable def roi (q m A M : ℝ) :=
  M-A*(2*quadraticCoef (actualT0 q m) (actualD q m) (q*q)+
    linearCoef (actualT0 q m) (sourceρ m) (actualD q m) (q*q)+actualD q m*sourceρ m/m)/2
noncomputable def c4ori (q m A M : ℝ) := (A*actualD q m)^2/(8*roi q m A M)
noncomputable def kOri (q m A M : ℝ) :=
  let Q := quadraticCoef (actualT0 q m) (actualD q m) (q*q)
  let J := linearCoef (actualT0 q m) (sourceρ m) (actualD q m) (q*q)
  moveK m (sourceρ m) (A*actualD q m) (A*(Q-J)) (c4ori q m A M)
noncomputable def lOri (q m A M : ℝ) :=
  let Q := quadraticCoef (actualT0 q m) (actualD q m) (q*q)
  let J := linearCoef (actualT0 q m) (sourceρ m) (actualD q m) (q*q)
  moveL m q (sourceρ m) (A*actualD q m) (A*(Q-J)) (A*Q) (c4ori q m A M)

theorem actual_original_lower_orientation_analytic {I J : Type*} [Fintype I] [Fintype J]
    (q m A M : ℝ) (w x : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ)
    (hm : 0.6112≤m) (hmq : m≤q) (hq : q≤0.8524)
    (hA : 0≤A) (hM : 0≤M)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (hx : ∀ i,x i∈Icc 0 1)
    (hmx : ∑ i,w i*x i=m)
    (he : ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q)
    (he30 : (0.30:ℝ)≤∑ i,w i*bitEntropy (x i))
    (hv : ∀ j,0≤v j) (hcell : ∀ j i k,0≤cell j i k)
    (hcell1 : ∀ j,∑ k,∑ i,cell j i k=1)
    (hprod : ∀ i k,∑ j,v j*cell j i k=w i*w k)
    (hR : 0<roi q m A M) (hK : 0≤kOri q m A M) :
    let e := ∑ i,w i*bitEntropy (x i)
    let ph (j : J) := ∑ k,∑ i,cell j i k*(x i*x k)
    let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
    let th (j : J) := bh j/(1-ph j)
    A*orientationFitPay q m (sourceρ m)-c4ori q m A M*(q-m)^2-
      sourceMomentCost q 0.48 (m*(q-m)) (original_low_up q m e) (kOri q m A M) (lOri q m A M)*
        lawContrast q m w x
      ≤ A*(∑ j,v j*((1-ph j)*KL (th j) (sourceρ m)))+
        M*(∑ j,v j*(∑ k,∑ i,cell j i k*KL (x i*x k) (ph j))) := by
  dsimp only
  let ρ := sourceρ m
  let τ := actualT0 q m
  let d := actualD q m
  let b := q*q
  let Q := quadraticCoef τ d b
  let J0 := linearCoef τ ρ d b
  let C := polyConstant τ ρ d b
  let c4 := c4ori q m A M
  let Y := fixedMomentPart m A Q J0 C
  let u2 := ∑ i,w i*(x i)^2
  let u3 := ∑ i,w i*(x i)^3
  let D := lawContrast q m w x
  let U := original_low_up q m (∑ i,w i*bitEntropy (x i))
  let P := sourceMomentCost q 0.48 (m*(q-m)) U (kOri q m A M) (lOri q m A M)
  have q0 : 0<q := by linarith
  have q1 : q<1 := by linarith
  have qI : q∈Ioo (0:ℝ) 1 := ⟨q0,q1⟩
  have bI : b∈Ioc (0:ℝ) 1 := ⟨mul_pos q0 q0,by change q*q≤1; nlinarith [mul_pos q0 (sub_pos.mpr q1)]⟩
  have mI : m∈Ioo (0:ℝ) 1 := ⟨by linarith,hmq.trans_lt q1⟩
  have T := actual_original_orientation_pair_variance τ ρ d b m A M w x v cell
    (actualT0_range q m hm hmq q1) bI (actualD_nonneg q m mI.1 hmq q1)
    mI.1 hA hM hw hw1 hx hmx rfl hv hcell hcell1 hprod hR
  have TM := actual_orientation_polynomial_is_moments w x m ρ τ d b A c4 hw1 hmx mI.1 rfl
  dsimp only at T TM
  change A*pairMean w (fun i k=>orientationPolyPay τ ρ d b (x i*x k) (orientS ρ (x i) (x k)))-
    c4*((u2-m^2)^2/m^2)≤_ at T
  rw [TM] at T
  change Y+orientMoment m ρ (A*d) (A*(Q-J0)) (A*Q) c4 u2 u3≤_ at T
  have F := fitted_as_original_moments q m ρ A c4 hm hmq q1 rfl
  change A*orientationFitPay q m ρ-c4*(q-m)^2=
    Y+orientMoment m ρ (A*d) (A*(Q-J0)) (A*Q) c4 (m*q) (m*q^2) at F
  have U0 : 0≤u2 := Finset.sum_nonneg fun i _=>mul_nonneg (hw i) (sq_nonneg _)
  have Q0 : 0≤Q := by
    have τI : τ∈Ioo (0:ℝ) 1 := ⟨(actualT0_range q m hm hmq q1).1,by linarith [(actualT0_range q m hm hmq q1).2]⟩
    have H := tilted_interior (d:=d) (x:=b) τI
    exact div_nonneg (KL_nonneg_exact τI ⟨H.1.le,H.2.le⟩) (sq_nonneg _)
  have W := original_moment_quadratic_transport q m ρ (A*d) (A*(Q-J0)) (A*Q) c4 u2 u3
    q0.le mI.1 U0 (actual_third_moment_lower w x m mI.1 hw (fun i=>(hx i).1) hmx)
    (mul_nonneg hA Q0)
  have B := actual_original_low_up_down q m w x mI hx hw hw1 hmx he30
  have e' (i : I) : w i*x i*A0 (x i)=w i*bitEntropy (x i) := by
    unfold A0
    by_cases z : x i=0
    · simp [z,bitEntropy,FranklV10Coupling.entropyTerm]
    · field_simp <;> ring
  have efit : ∑ i,w i*x i*A0 (x i)=m*A0 q := by
    simp_rw [e']
    simpa [A0,mul_div_assoc] using he
  have ⟨Dn,Dp⟩ := original_actual_orientation_moment_moves q m w x
    ⟨hm.trans hmq,hq⟩ hw hx hmx efit
  change (1/2:ℝ)*(m*q-u2)≤D at Dn
  change ((1-q)/2)*(u2-m*q)≤D at Dp
  have D0 : 0≤D := (actual_law_contrast_bounds q m w x qI hx hw hw1 hmx he).1
  have dN : (0.48:ℝ)*(-(u2-m*q))≤D := by
    rcases le_total 0 (m*q-u2) with G|G
    · have X := mul_le_mul_of_nonneg_right (by norm_num : (0.48:ℝ)≤1/2) G
      nlinarith only [X,Dn]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)).trans D0
  have MP := original_two_sided_moment_cost q 0.48 (m*(q-m)) U (kOri q m A M) (lOri q m A M)
    (u2-m*q) D q1 (by norm_num) hK D0 B.2 (by simpa only [neg_mul] using B.1) Dp dN
  change -P*D≤-moveK m ρ (A*d) (A*(Q-J0)) c4*(u2-m*q)^2+
    moveL m q ρ (A*d) (A*(Q-J0)) (A*Q) c4*(u2-m*q) at MP
  have Pay := MP.trans W
  change A*orientationFitPay q m ρ-c4*(q-m)^2-P*D≤_
  linear_combination Pay + T + F


theorem original_lower_analytic_to_record {I J : Type*} [Fintype I] [Fintype J]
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
    (F : 0<fitted q m+sourceA*orientationFitPay q m (sourceρ m)-c4ori q m sourceA histPrice*(q-m)^2)
    (G : sourceMomentCost q 0.48 (m*(q-m)) (original_low_up q m (m*bitEntropy q/q))
      (kOri q m sourceA histPrice) (lOri q m sourceA histPrice)≤transfer q m) :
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
  have D := (actual_law_contrast_bounds q m w x Q0 hx hw hw1 hmx he).1
  have E := actual_early_law_transport q m w x Q M0 hmq hx hw hw1 hmx he
  have A := actual_original_lower_orientation_analytic q m sourceA histPrice w x v cell hm hmq hq
    sourceA_nonneg histPrice_pos.le hw hw1 hx hmx he he30 hv hcell hcell1 hprod hR hK
  rw [he] at A
  dsimp only at A
  have H := actual_pooled_coarse_Jensen w x v cell hx hv hcell hcell1 hprod
  dsimp only at H
  have T := mul_le_mul_of_nonneg_right G D
  change fitted q m+transfer q m*lawContrast q m w x≤literalEarlyLaw q m w x at E
  unfold literalEarlyLaw common paperEarlyDelta histPrice at *
  linear_combination E + A + T + H + hBR + F

end FranklV22YZEarlyOrientationSourceProof
#print axioms FranklV22YZEarlyOrientationSourceProof.original_lower_analytic_to_record
#print axioms FranklV22YZEarlyOrientationSourceProof.actual_original_lower_orientation_analytic
