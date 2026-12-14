import Suite.FranklV22YZLateS30Outer001RowAssembly

namespace FranklV22YZLateS30Outer001RowAssembly
open Finset Set FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (check actual_normalized_formula_from_tile_check)
open FranklV22YZLateS30Original001LabelledConsumer
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

def reprice (r : Row) (eta : ℚ) : Row := { r with eta := eta }

/-- The nonnegative reciprocal multiplier is an auxiliary certificate price.
Only this price can change: the actual m0, roots, allowance, q range and
historical accounting are all the original rebuilt tile's parameters. -/
theorem original_001_row_from_repriced_directed_tiles {C I : Type*} [Fintype C] [Fintype I]
    (D : Design) (N : 0<D.tiles) (AB : D.lo≤D.hi)
    (A : 0<(D.lo:ℝ)) (B : (D.hi:ℝ)≤(roof:ℝ))
    (cert : ∀ i<D.tiles, ∃ (r : FranklV22YZLateOuterRowCoefficients.Row)
      (eta slope intercept target : ℚ) (depth : ℕ),
      build (tileAt D i) D.forced D.factor D.fee=some r ∧
      0≤(target:ℝ) ∧ check (reprice r eta) (tileAt D i) slope intercept target depth=true)
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Icc (D.lo:ℝ) (D.hi:ℝ))
    (M : 0.6112≤m) (Mforced : (D.forced:ℝ)≤m) (E : (0.295:ℝ)≤m*A0 q)
    (account : ∀ r i, build (tileAt D i) D.forced D.factor D.fee=some r →
      labelledLower r v w z m≤score/sourceT) :
    0<score := by
  obtain ⟨i,hi,QI⟩ := actual_uniform_tiles_cover D N Q
  obtain ⟨r,eta,s,b,t,d,Hr,T,Hc⟩ := cert i hi
  have roof1 : (roof:ℝ)<1 := by norm_num [roof]
  have qi : q∈Ioo (0:ℝ) 1 := ⟨A.trans_le Q.1,Q.2.trans_lt (B.trans_lt roof1)⟩
  have L := actual_tile_left_in_original_band D N AB hi
  have ML := build_mean_le Hr ⟨A.trans_le L.1,L.2.trans (B.trans roof1.le)⟩
    ⟨qi.1,qi.2.le⟩ QI M Mforced E
  obtain ⟨Ea,m0,_⟩ := build_fixes_allowance_and_floor Hr
  have AC : admissible (reprice r eta)=true := by
    have h := Hc
    unfold check at h
    exact (Bool.and_eq_true_iff.mp h).1
  obtain ⟨_,Tau,_,D0,Rad,_,_,_,_,_⟩ := admissible_sound AC
  change 0<(r.tau:ℝ) at Tau
  change 0<(r.m:ℝ)^2*(r.tau:ℝ)^2-FranklV22YZLateFirstOuterConfig.trueDelta*0.09 at Rad
  apply original_allowance001_labelled_law_from_actual_tile r v w z m q score
    hv0 hv hw0 hw hz hm he qi (Q.2.trans B) m0 ML Ea Tau D0 Rad _ (account r i Hr)
  intro p x pp S X FIT CAP
  exact T.trans_lt (actual_normalized_formula_from_tile_check (reprice r eta) p x q s b t d QI pp S X FIT CAP Hc)

end FranklV22YZLateS30Outer001RowAssembly
#print axioms FranklV22YZLateS30Outer001RowAssembly.original_001_row_from_repriced_directed_tiles
