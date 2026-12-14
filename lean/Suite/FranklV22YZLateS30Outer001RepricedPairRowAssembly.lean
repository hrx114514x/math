import Suite.FranklV22YZLateS30Outer001RepricedRowAssembly

namespace FranklV22YZLateS30Outer001RowAssembly
open Finset Set FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Original001LabelledConsumer
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateS30PairToFinite (fitted_pairs_imply_finite_paid)
open FranklV22YZLateS30FinitePaidMean (remove_nonpositive_reciprocal_price)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (roof beta offset)
open FranklV22YZEarlyRawTransfer (sourceT sourceΓ)
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

/-- Whole original labelled row from literal fitted pair checks for each
actual closed cell. The optimizer need not retain the physical cap;
the nonnegative reciprocal price is debited from the input finite
law before the support reduction. -/
theorem original_001_row_from_repriced_fitted_pair_tiles {C I : Type*} [Fintype C] [Fintype I]
    (D : Design) (N : 0<D.tiles) (AB : D.lo≤D.hi)
    (A : 0<(D.lo:ℝ)) (B : (D.hi:ℝ)≤(roof:ℝ))
    (cert : ∀ i<D.tiles, ∃ (r : Row) (eta : ℚ),
      build (tileAt D i) D.forced D.factor D.fee=some r ∧
      admissible (reprice r eta)=true ∧
      (∀ {q u v w : ℝ}, Holds (tileAt D i) q →
        0<u → u≤v → v≤1 → w∈Icc (0:ℝ) 1 → w*A0 u+(1-w)*A0 v=A0 q →
        0<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
          (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (eta:ℝ)
          (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) u v w))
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
  obtain ⟨r,eta,Hr,AC,pairs⟩ := cert i hi
  have roof1 : (roof:ℝ)<1 := by norm_num [roof]
  have qi : q∈Ioo (0:ℝ) 1 := ⟨A.trans_le Q.1,Q.2.trans_lt (B.trans_lt roof1)⟩
  have L := actual_tile_left_in_original_band D N AB hi
  have ML := build_mean_le Hr ⟨A.trans_le L.1,L.2.trans (B.trans roof1.le)⟩
    ⟨qi.1,qi.2.le⟩ QI M Mforced E
  obtain ⟨Ea,m0,_⟩ := build_fixes_allowance_and_floor Hr
  obtain ⟨_,Tau,Eta,D0,Rad,In,_,_,_,_⟩ := admissible_sound AC
  have Ac : labelledLower (reprice r eta) v w z m≤score/sourceT := by
    simpa only [labelledLower,reprice] using account r i Hr
  apply original_allowance001_labelled_law_from_actual_tile (reprice r eta) v w z m q score
    hv0 hv hw0 hw hz hm he qi (Q.2.trans B) m0 ML Ea Tau D0 Rad _ Ac
  intro p x pp S X FIT CAP
  classical
  have P : p∈meanSimplex (fun i=>A0 (x i)) (A0 q) := ⟨pp,S,FIT⟩
  have H := fitted_pairs_imply_finite_paid (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (eta:ℝ) (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) q x p In X P
    (fun U O V W E=>pairs QI U O V W E)
  exact remove_nonpositive_reciprocal_price (reprice r eta) p x q P Eta
    (by simpa only [div_eq_mul_inv] using CAP) H

end FranklV22YZLateS30Outer001RowAssembly
#print axioms FranklV22YZLateS30Outer001RowAssembly.original_001_row_from_repriced_fitted_pair_tiles
