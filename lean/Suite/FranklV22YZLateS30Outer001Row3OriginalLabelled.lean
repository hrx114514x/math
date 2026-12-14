
import Suite.FranklV22YZLateS30Outer001Row3CompactPrefixConsumer
import Suite.FranklV22YZLateS30Outer001Row3OriginalPendingCompact

namespace FranklV22YZLateS30Outer001Row3OriginalLabelled
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001Row3PrefixTail (qCell buildCell)
open FranklV22YZLateS30Outer001DirectedAffine (cutoff cutoffQ)
open FranklV22YZLateS30Outer001Row3OriginalPendingCompact
open FranklV22YZLateS30Outer001Row3CompactPrefixConsumer
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyRawTransfer (sourceT sourceΓ)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV10MaskedConstants (bitEntropy)

theorem original_row3_all_labelled_histories
    {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (qBand : q∈Icc (0.850:ℝ) 0.902)
    (mFloor : 0.64≤m) (eFloor : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  refine original_row3_labelled_histories_from_compact_prefix ?_ v w z m q score
    hv0 hv hw0 hw hz hm he qBand mFloor eFloor account
  intro i r q' x y w' HI HR HQ hcut hxq hqy hy HW HF
  have HQ0 : q'∈Ioc (0:ℝ) 1 :=
    row3_q_legal (show i<FranklV22YZLateS30Outer001TileParameters.row3.tiles by
      exact HI.trans (by decide : 20<34)) HQ
  have HCut : (0:ℝ)<cutoff := by norm_num [cutoff,cutoffQ]
  have HX0 : x∈Ioc (0:ℝ) 1 := ⟨HCut.trans_le hcut,hxq.trans (hqy.trans hy)⟩
  have HY0 : y∈Ioc (0:ℝ) 1 := ⟨HQ0.1.trans_le hqy,hy⟩
  have H := original_prefix_compact_actual HI HR HQ HQ0 HX0 HY0 (hxq.trans hqy) hcut HW HF
  exact (show 0<genuinePaidPair r x y w' from H)

end FranklV22YZLateS30Outer001Row3OriginalLabelled
#print axioms FranklV22YZLateS30Outer001Row3OriginalLabelled.original_row3_all_labelled_histories
