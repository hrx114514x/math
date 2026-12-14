import Suite.FranklV22YZLateS30ActualLabelledOuter
import Suite.FranklV22YZLateS30AffineAtActualTile

namespace FranklV22YZLateS30Original001LabelledConsumer
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceS sourceT)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterFittedScore (actual_B5_outer_fitted_formula)
open FranklV22YZLateOuterMeanTransport (normalizedFormula true_S30_normalized_lower_mean_transfer)
open FranklV22YZLateOuterNumerator (normalizedTail roof physical_offset_exact
  both_original_allowances_paid_on_entire_mean_interval)
open FranklV22YZLateS30FinitePaidMean (actualNormalizedFormula)
open FranklV22YZLateS30ActualLabelledOuter (labelled_fit_is_above_mean labelledLower)

theorem actual_allowance001_normalized_tail_mono {q : ℝ}
    (Q : q∈Ioo (0:ℝ) 1) (Qr : q≤(roof:ℝ)) :
    MonotoneOn (normalizedTail (0.001:ℚ) q) (Icc (0.6112:ℝ) 0.91324) := by
  have D {t : ℝ} (T : t∈Icc (0.6112:ℝ) 0.91324) :
      ∃ d,HasDerivAt (normalizedTail (0.001:ℚ) q) (d/t^3) t ∧ 0<d/t^3 := by
    obtain ⟨d,E,G⟩ := (both_original_allowances_paid_on_entire_mean_interval T.1 T.2 Q Qr).1
    exact ⟨d,E,div_pos (by linarith only [G]) (pow_pos (by linarith only [T.1]) _)⟩
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro t T
    obtain ⟨_,E,_⟩ := D T
    exact E.continuousAt.continuousWithinAt
  · intro t T
    rw [interior_Icc] at T
    obtain ⟨_,E,_⟩ := D ⟨T.1.le,T.2.le⟩
    exact E.differentiableAt.differentiableWithinAt
  · intro t T
    rw [interior_Icc] at T
    obtain ⟨_,E,G⟩ := D ⟨T.1.le,T.2.le⟩
    rw [E.deriv]
    exact G.le

/-- Literal labelled-history consumer for the first four S30 rows. A tile
may discharge the comparison at its admissible comparison mean using any
sound proof of the actual normalized expression (including the affine driver). -/
theorem original_allowance001_labelled_law_from_actual_tile {C I : Type*} [Fintype C] [Fintype I]
    (r : Row) (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Ioo (0:ℝ) 1) (Qr : q≤(roof:ℝ))
    (floor : 0.6112≤(r.m:ℝ)) (Mm : (r.m:ℝ)≤m)
    (Ea : r.allowance=(0.001:ℚ)) (T : 0<(r.tau:ℝ))
    (D0 : 0≤trueDelta) (R : 0<(r.m:ℝ)^2*(r.tau:ℝ)^2-trueDelta*0.09)
    (H : ∀ (p x : C→ℝ), (∀ i,0≤p i) → (∑ i,p i)=1 →
      (∀ i,x i∈Ioc (0:ℝ) 1) → (∑ i,p i*A0 (x i))=A0 q →
      (r.m:ℝ)*(∑ i,p i*(x i)⁻¹)≤1 → 0<actualNormalizedFormula r p x q (r.m:ℝ))
    (account : labelledLower r v w z m≤score/sourceT) :
    0<score := by
  classical
  have m0pos : 0<(r.m:ℝ) := by linarith only [floor]
  have mpos : 0<m := m0pos.trans_le Mm
  have MQ := labelled_fit_is_above_mean v w z m q mpos hv0 hv hw0 hw hz hm he ⟨Q.1,Q.2.le⟩
  have mroof : m≤(0.91324:ℝ) := by
    simpa only [roof,Rat.cast_ofScientific] using MQ.trans Qr
  have mlt : m<1 := MQ.trans_lt Q.2
  have MS : sourceS≤m := by norm_num [sourceS] at floor ⊢; exact floor.trans Mm
  have RadM := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ m0pos.le Mm 2) (sq_nonneg (r.tau:ℝ))
  have Rad : m^2*(r.tau:ℝ)^2>trueDelta*0.09 := by linarith only [R,RadM]
  obtain ⟨x,p,XP,PS,PF,RC,E⟩ := actual_B5_outer_fitted_formula v w z m q score trueK trueDelta
    (r.tau:ℝ) (r.allowance:ℝ) hv0 hv hw0 hw hz MS mlt T Rad hm he account
  have Pp : ∀ i,0≤p i := fun i=>(XP i).2
  have Xp : ∀ i,x i∈Ioc (0:ℝ) 1 := fun i=>(XP i).1
  have nn : 0≤∑ i,p i*(x i)⁻¹ := sum_nonneg fun i _=>mul_nonneg (Pp i) (inv_nonneg.mpr (Xp i).1.le)
  have cap0 := (mul_le_mul_of_nonneg_right Mm nn).trans RC
  have pos0 := H p x Pp PS Xp PF cap0
  have tail : normalizedTail r.allowance q (r.m:ℝ)≤normalizedTail r.allowance q m := by
    rw [Ea]
    exact actual_allowance001_normalized_tail_mono Q Qr ⟨floor,Mm.trans mroof⟩
      ⟨floor.trans Mm,mroof⟩ Mm
  have tr := true_S30_normalized_lower_mean_transfer p x q trueK (r.tau:ℝ) trueDelta
    (r.m:ℝ) m r.allowance ⟨m0pos,Mm.trans_lt mlt⟩ ⟨mpos,mlt⟩ Mm Pp Xp T D0 R tail
  have pos : 0<actualNormalizedFormula r p x q m := pos0.trans_le tr
  have E' : actualNormalizedFormula r p x q m≤score/(sourceT*m^2) := by
    unfold actualNormalizedFormula normalizedFormula normalizedTail
    rw [physical_offset_exact mpos mlt r.allowance]
    linear_combination E
  have D : 0<sourceT*m^2 := mul_pos (by norm_num [sourceT]) (pow_pos mpos 2)
  exact (by simpa only [zero_mul] using (lt_div_iff₀ D).1 (pos.trans_le E'))

end FranklV22YZLateS30Original001LabelledConsumer
#print axioms FranklV22YZLateS30Original001LabelledConsumer.original_allowance001_labelled_law_from_actual_tile
