import Suite.FranklV22YZB18LiteralB37
import Suite.FranklV22YZB18ActualRankSign

namespace FranklV22YZB18LiteralB37
open Real Set Finset
open FranklV22YZLateS30RawAccount
open FranklV22YZB18SameReceiptBridge (pairLaw)
open FranklV22YZB18ReceiverB47 (sourceCountOne)
open FranklV22YZB18CalibratedCountEndpoints (ellAt)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18LiteralIdentity (actualScalar)
open FranklV22YZB18SlopePrice (Da)
open FranklV22YZB20ActualCommon (tplus commonKernel)
open FranklV22YZLateB18CountInterface (avg)
open FranklV22YZLateRankMeanMonotone (normRank)
open FranklV22YZEarlyRawTransfer (sourceS sourceθ sourceT sourceΓ sourceν)
open FranklV22YZEarlyTangent (A0)

variable {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]

/-- Strict first-range B.37 with only the genuinely distinct B.18(i) numerical
scalar left open (and the retained payments' existing physical signs explicit).
No arbitrary count or common-support bounds remain. -/
theorem original_B37_strict_from_actual_scalar
    (v : C→ℝ) (w z : C→I→ℝ) (countPrefix : (C×I)→(C×I)→J) (defaultWord : C×I)
    (m q ζ recv mask pooled early : ℝ)
    (V0 : ∀ c,0≤v c) (V1 : ∑ c,v c=1)
    (W0 : ∀ c i,0≤w c i) (W1 : ∀ c,∑ i,w c i=1) (Z : ∀ c i,z c i∈Icc (0:ℝ) 1)
    (HM : m∈Icc (0.6112:ℝ) 0.640) (HQ : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q)
    (Mean : ∑ c,v c*(∑ i,w c i*z c i)=m)
    (Fit : historyE v w z=m*A0 q) (Z0 : 0≤ζ) (Z1 : ζ≤m*(1-m))
    (RE : 0≤recv) (MA : 0≤mask) (PO : 0≤pooled) (EA : 0≤early)
    (originalB18i : 0.000000017+2.30*m^2*(m-sourceS)<
      actualScalar (pairLaw v w) (fun s=>pairOm z s.1 s.2) (φ (ellAt m q))
        m (ellAt m q) (m*A0 q) (tplus m q)
        (∑ c,v c*(∑ i,w c i*commonKernel m q (z c i)))) :
    let R := receiverOfReceipt v w countPrefix defaultWord V0 W0
    0<lateScore m ζ (delta m (historyE v w z) (historyU v w z) (historyCommonU v w z)
      (historyVar v w z m) (histAlpha R z m) (histGK R z) (originalD R z m))
      (historyHinge v w z) recv mask pooled +0.00145+early/originalR := by
  classical
  dsimp only
  let R := receiverOfReceipt v w countPrefix defaultWord V0 W0
  have M1 : m<1 := by linarith [HM.2]
  have HS : sourceS=(0.6112:ℝ) := by norm_num [sourceS]
  have M0 : sourceS≤m := HS.trans_le HM.1
  have BB : 0≤originalB := by norm_num [originalB,sourceT,sourceν,sourceΓ,sourceS]
  have LL : 0≤originalL := by norm_num [originalL,sourceT,sourceΓ,sourceS]
  have RR : 0<originalR := by norm_num [originalR,sourceθ,sourceS]
  have G : 0≤histGK R z := (actual_receiver_mixed_loss R z m HM.1 M1 V1 W1 Z Mean).2.1
  have RN := FranklV22YZB18ActualRankSign.original_B37_rank_nonnegative M0 M1 Z0 Z1
  have Sp : 0<actualScalar (pairLaw v w) (fun s=>pairOm z s.1 s.2) (φ (ellAt m q))
        m (ellAt m q) (m*A0 q) (tplus m q)
        (∑ c,v c*(∑ i,w c i*commonKernel m q (z c i))) :=
    (add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg m)) (sub_nonneg.mpr M0))).trans originalB18i
  obtain ⟨CS,τ,Min,LB⟩ := actual_original_B37_lower v w z countPrefix defaultWord
    m q ζ recv mask pooled early V0 V1 W0 W1 Z HM HQ MQ Mean Fit
  have O : 0≤avg R.weights (fun j=>(sourceCountOne R z j-τ j)^2/(1-recOm R z j)) := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (R.weight_nonneg j) (div_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (FranklV22YZLateS30RawPayments.actual_pair_predictor_legal R z Z j).2))
  have D : 0≤Da := sub_nonneg.mpr sourceA_above_weighted_trigger
  have PosCount := mul_nonneg (by norm_num : (0:ℝ)≤8.14) G
  have PosO := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) D) O
  have PosRnk := mul_nonneg LL RN
  have PosRecv := mul_nonneg BB RE
  have PosMask := mul_nonneg LL MA
  have PosEarly := div_nonneg EA RR.le
  linarith only [LB,CS,Sp,PosCount,PosO,PosRnk,PosRecv,PosMask,PO,PosEarly]

end FranklV22YZB18LiteralB37
#print axioms FranklV22YZB18LiteralB37.original_B37_strict_from_actual_scalar
