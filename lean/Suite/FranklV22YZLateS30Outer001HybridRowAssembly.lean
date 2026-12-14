import Suite.FranklV22YZLateS30Outer001RowAssembly

namespace FranklV22YZLateS30Outer001RowAssembly
open Finset Set FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Original001LabelledConsumer
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateS30PairToFinite (fitted_pairs_imply_finite_paid)
open FranklV22YZLateS30FinitePaidMean (actualNormalizedFormula remove_nonpositive_reciprocal_price)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (roof beta offset)
open FranklV22YZEarlyRawTransfer (sourceT sourceΓ)
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

theorem actual_fitted_pairs_imply_positive_normalized_001_tile
    {C : Type*} [Fintype C] (r : Row) (p x : C→ℝ) (q : ℝ)
    (AC : admissible r=true) (PP : ∀ j,0≤p j) (S : ∑ j,p j=1)
    (X : ∀ j,x j∈Ioc (0:ℝ) 1) (FIT : ∑ j,p j*A0 (x j)=A0 q)
    (CAP : (r.m:ℝ)*(∑ j,p j*(x j)⁻¹)≤1)
    (pairs : ∀ {u v w : ℝ}, 0<u → u≤v → v≤1 → w∈Icc (0:ℝ) 1 →
        w*A0 u+(1-w)*A0 v=A0 q →
        0<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
          (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
          (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) u v w) :
    0<actualNormalizedFormula r p x q (r.m:ℝ) := by
  classical
  obtain ⟨_,_,Eta,_,_,In,_,_,_,_⟩ := admissible_sound AC
  have P : p∈meanSimplex (fun i=>A0 (x i)) (A0 q) := ⟨PP,S,FIT⟩
  have H := fitted_pairs_imply_finite_paid (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ) (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) q x p In X P pairs
  exact remove_nonpositive_reciprocal_price r p x q P Eta
    (by simpa only [div_eq_mul_inv] using CAP) H

/-- Same original labelled row, allowing different sound solvers on
different original cells: a full pair proof, an affine certificate or
any proof of the exact normalized expression under the original cap. -/
theorem original_001_row_from_any_actual_finite_tile_solver {C I : Type*} [Fintype C] [Fintype I]
    (D : Design) (N : 0<D.tiles) (AB : D.lo≤D.hi)
    (A : 0<(D.lo:ℝ)) (B : (D.hi:ℝ)≤(roof:ℝ))
    (cert : ∀ i<D.tiles, ∃ (r : Row),
      build (tileAt D i) D.forced D.factor D.fee=some r ∧ admissible r=true ∧
      (∀ {q : ℝ}, Holds (tileAt D i) q → ∀ (p x : C→ℝ),
        (∀ j,0≤p j) → (∑ j,p j)=1 → (∀ j,x j∈Ioc (0:ℝ) 1) →
        (∑ j,p j*A0 (x j))=A0 q → (r.m:ℝ)*(∑ j,p j*(x j)⁻¹)≤1 →
        0<actualNormalizedFormula r p x q (r.m:ℝ)))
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
  obtain ⟨r,Hr,AC,finite⟩ := cert i hi
  have roof1 : (roof:ℝ)<1 := by norm_num [roof]
  have qi : q∈Ioo (0:ℝ) 1 := ⟨A.trans_le Q.1,Q.2.trans_lt (B.trans_lt roof1)⟩
  have L := actual_tile_left_in_original_band D N AB hi
  have ML := build_mean_le Hr ⟨A.trans_le L.1,L.2.trans (B.trans roof1.le)⟩
    ⟨qi.1,qi.2.le⟩ QI M Mforced E
  obtain ⟨Ea,m0,_⟩ := build_fixes_allowance_and_floor Hr
  obtain ⟨_,Tau,Eta,D0,Rad,In,_,_,_,_⟩ := admissible_sound AC
  apply original_allowance001_labelled_law_from_actual_tile r v w z m q score
    hv0 hv hw0 hw hz hm he qi (Q.2.trans B) m0 ML Ea Tau D0 Rad _ (account r i Hr)
  exact finite QI

end FranklV22YZLateS30Outer001RowAssembly
#print axioms FranklV22YZLateS30Outer001RowAssembly.original_001_row_from_any_actual_finite_tile_solver
