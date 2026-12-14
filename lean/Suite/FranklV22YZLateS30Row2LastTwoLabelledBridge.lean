import Suite.FranklV22YZLateS30Row2LastTwoCompactInterior
import Suite.FranklV22YZLateS30Row2LastTwoRepricedTail
import Suite.FranklV22YZLateS30Outer001RepricedPairRowAssembly
import Suite.FranklV22YZLateS30Outer001FourthRowLastLabelled

namespace FranklV22YZLateS30Row2LastTwoLabelledBridge
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters (tileAt row2 admissible admissible_sound build_mean_le build_fixes_allowance_and_floor)
open FranklV22YZLateS30Outer001DirectedAffine (cutoff cutoffQ)
open FranklV22YZLateS30Outer001RowAssembly (reprice)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Original001LabelledConsumer
open FranklV22YZLateS30Row2LastTwoRepricedTail (qCell buildCell row2TailCheck exact_last_two_repriced_tail_checks original_row2_tail_actual)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterNumerator (roof beta offset)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateS30PairToFinite (fitted_pairs_imply_finite_paid)
open FranklV22YZLateS30FinitePaidMean (remove_nonpositive_reciprocal_price)
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZEarlyRawTransfer (sourceT sourceΓ)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

theorem repriced_last_two_has_actual_row (i : ℕ) (I : i∈([14,15]:List ℕ)) :
    ∃ r, buildCell i=some r ∧ admissible (reprice r 0.012)=true := by
  have H := (List.all_eq_true.mp exact_last_two_repriced_tail_checks) i I
  unfold row2TailCheck at H
  cases R : buildCell i with
  | none => simp [R] at H
  | some r =>
    rw [R] at H
    exact ⟨r,rfl,(Bool.and_eq_true_iff.mp H).1⟩

theorem last_two_original_histories_from_compact
    {C I : Type*} [Fintype C] [Fintype I]
    (compact : ∀ {i : ℕ} {r : Row} {q x y w : ℝ}, i∈([14,15]:List ℕ) →
      buildCell i=some r → Holds (qCell i) q → q∈Ioc (0:ℝ) 1 →
      x∈Ioc (0:ℝ) 1 → y∈Ioc (0:ℝ) 1 → x≤y → cutoff≤x →
      w∈Icc (0:ℝ) 1 → w*A0 x+(1-w)*A0 y=A0 q →
      0<genuinePaidPair (reprice r 0.012) x y w)
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (qBand : q∈Icc (0.85525:ℝ) 0.856)
    (mFloor : 0.625≤m) (eFloor : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  have tiled : ∃ i∈([14,15]:List ℕ),Holds (qCell i) q := by
    rcases le_total q (0.855625:ℝ) with L|R
    · refine ⟨14,by decide,?_⟩
      constructor
      · convert qBand.1 using 1 <;> norm_num [qCell,tileAt,row2]
      · convert L using 1 <;> norm_num [qCell,tileAt,row2]
    · refine ⟨15,by decide,?_⟩
      constructor
      · convert R using 1 <;> norm_num [qCell,tileAt,row2]
      · convert qBand.2 using 1 <;> norm_num [qCell,tileAt,row2]
  obtain ⟨i,it,QI⟩ := tiled
  obtain ⟨r,Hr,Adm⟩ := repriced_last_two_has_actual_row i it
  have qLegal : q∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85525).trans_le qBand.1,
    qBand.2.trans_lt (by norm_num)⟩
  have Qlo : ((qCell i).lo:ℝ)∈Ioc (0:ℝ) 1 := by
    have T : i=14 ∨ i=15 := by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using it
    rcases T with rfl|rfl <;> norm_num [qCell,tileAt,row2,Set.mem_Ioc]
  have M0 : 0.6112≤m := (by norm_num : (0.6112:ℝ)≤0.625).trans mFloor
  have MF : (row2.forced:ℝ)≤m := by simpa only [row2,Rat.cast_ofScientific] using mFloor
  have Qroof : q≤(roof:ℝ) := qBand.2.trans (by norm_num [roof])
  have ML := build_mean_le Hr Qlo ⟨qLegal.1,qLegal.2.le⟩ QI M0 MF eFloor
  obtain ⟨Ea,mr,_⟩ := build_fixes_allowance_and_floor Hr
  obtain ⟨_,Tau,Eta,D0,Rad,In,_,_,_,_⟩ := admissible_sound Adm
  have Ac : labelledLower (reprice r 0.012) v w z m≤score/sourceT := by
    simpa only [labelledLower,reprice,accountingRow,Ea] using account
  apply original_allowance001_labelled_law_from_actual_tile (reprice r 0.012) v w z m q score
    hv0 hv hw0 hw hz hm he qLegal Qroof mr ML Ea Tau D0 Rad _ Ac
  intro p x pp S X Fit CAP
  classical
  have P : p∈meanSimplex (fun i=>A0 (x i)) (A0 q) := ⟨pp,S,Fit⟩
  have H := fitted_pairs_imply_finite_paid (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) ((reprice r 0.012).eta:ℝ)
    (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) q x p In X P ?_
  · exact remove_nonpositive_reciprocal_price (reprice r 0.012) p x q P Eta
      (by simpa only [div_eq_mul_inv] using CAP) H
  · intro u y a U O Y W F
    have U0 : u∈Ioc (0:ℝ) 1 := ⟨U,O.trans Y⟩
    have Y0 : y∈Ioc (0:ℝ) 1 := ⟨U.trans_le O,Y⟩
    have Q0 : q∈Ioc (0:ℝ) 1 := ⟨qLegal.1,qLegal.2.le⟩
    by_cases c : cutoff ≤ u
    · exact compact it Hr QI Q0 U0 Y0 O c W F
    · have c' : u≤cutoff := le_of_lt (lt_of_not_ge c)
      have QY := (actual_fitted_rate_between U0 Y0 Q0 O W F).2
      have Ui : u∈Ioo (0:ℝ) 1 := ⟨U,c'.trans_lt (by norm_num [cutoff,cutoffQ])⟩
      exact (by norm_num : (0:ℝ)≤0.001).trans_lt (original_row2_tail_actual it Hr QI Y0 QY Ui c' W F)

theorem original_last_two_row2_labelled_histories
    {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (qBand : q∈Icc (0.85525:ℝ) 0.856)
    (mFloor : 0.625≤m) (eFloor : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  refine last_two_original_histories_from_compact ?_ v w z m q score
    hv0 hv hw0 hw hz hm he qBand mFloor eFloor account
  intro i r q x y a it Hr HQ Q0 X0 Y0 XY CX W FIT
  have H := FranklV22YZLateS30Row2LastTwoCompactInterior.actual_last_two_compact
    it Hr HQ Q0 X0 Y0 XY CX W FIT
  exact (by norm_num : (0:ℝ)≤0.001).trans_lt H

end FranklV22YZLateS30Row2LastTwoLabelledBridge
#print axioms FranklV22YZLateS30Row2LastTwoLabelledBridge.last_two_original_histories_from_compact

#print axioms FranklV22YZLateS30Row2LastTwoLabelledBridge.original_last_two_row2_labelled_histories
