import Suite.FranklV22YZLateActualFitWindowEndpoint
import Suite.FranklV22YZLateS30FinitePaidMean
import Suite.FranklV22YZLateOuterFittedScore
import Suite.FranklV22YZLateOuterNumeratorBridge

namespace FranklV22YZLateS30ActualLabelledOuter
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateS30FinitePaidMean (actualNormalizedFormula exact_allowance136_finite_law_at_actual_mean)
open FranklV22YZLateOuterFittedScore (indepWeight actual_B5_outer_fitted_formula)
open FranklV22YZLateOuterMeanTransport (normalizedFormula)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateOuterNumerator (beta offset physicalOffset physical_offset_exact normalizedTail roof)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceS sourceΓ sourceT)
open FranklV22YZEarlyTangent (A0)

noncomputable def labelledLower {C I : Type*} [Fintype C] [Fintype I]
    (r : Row) (v : C→ℝ) (w z : C→I→ℝ) (m : ℝ) :=
  let c := fun j=>∑ i,w j i*z j i
  let e := ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))
  let u := ∑ j,v j*(∑ l,v l*(∑ i,w j i*(∑ a,w l a*bitEntropy (z j i*z l a))))
  let uc := ∑ j,v j*(∑ l,w j l*(∑ i,w j i*bitEntropy (z j i*z j l)))
  let vc := (∑ j,v j*(c j)^2)-m^2
  let hinge := ∑ j,v j*max 0 (0.09-c j)
  indepWeight m*u+sourceΓ*(uc-trueK*vc-trueDelta*hinge)-beta*e-
    physicalOffset (r.allowance:ℝ) m

theorem labelled_fit_is_above_mean {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q : ℝ) (m0 : 0<m)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Ioc (0:ℝ) 1) :
    m≤q := by
  let p : C×I→ℝ := fun j=>v j.1*w j.1 j.2
  let a : C×I→ℝ := fun j=>z j.1 j.2
  have pp : ∀ j,0≤p j := fun j=>mul_nonneg (hv0 _) (hw0 _ _)
  have P : ∑ j,p j=1 := by
    rw [Fintype.sum_prod_type]
    simpa only [p,←mul_sum,hw,mul_one] using hv
  have M : ∑ j,p j*a j=m := by
    rw [Fintype.sum_prod_type]
    simpa only [p,a,mul_assoc,←mul_sum] using hm
  have E : ∑ j,p j*bitEntropy (a j)=m*A0 q := by
    rw [Fintype.sum_prod_type]
    simpa only [p,a,mul_assoc,←mul_sum] using he
  obtain ⟨u,U,F⟩ := FranklV22YZLateActualFitKernel.actual_cell_fit_exists
    m p a m0 pp P (fun j=>hz j.1 j.2) M
  by_contra H
  have J : q<u := (lt_of_not_ge H).trans_le U.1
  have K := FranklV22YZLateActualFitWindowEndpoint.actual_A0_strict_closed Q
    ⟨m0.trans_le U.1,U.2⟩ J
  have N := mul_lt_mul_of_pos_left K m0
  rw [←F,←E] at N
  exact (lt_irrefl _) N

/-- Genuine two-level history statement matching the scalar step of B.5.
The score input is exactly the separately justified binomial/record lower accounting,
not an arbitrary fitted extremum or a two-rate premise on the raw predictor. -/
theorem original_allowance136_labelled_law {C I : Type*} [Fintype C] [Fintype I]
    (r : Row) (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Ioo (0:ℝ) 1) (Qr : q≤(roof:ℝ))
    (floor : 0.6112≤(r.m:ℝ)) (Mm : (r.m:ℝ)≤m)
    (Ea : r.allowance=(0.00136:ℚ)) (T : 0<(r.tau:ℝ)) (eta : 0≤(r.eta:ℝ))
    (D0 : 0≤trueDelta) (R : 0<(r.m:ℝ)^2*(r.tau:ℝ)^2-trueDelta*0.09)
    (coarse : coarseRowCheck r=true)
    (H : ∀ {u v w : ℝ}, 0<u → u≤v → v≤1 → w∈Icc (0:ℝ) 1 →
      w*A0 u+(1-w)*A0 v=A0 q →
      0<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK (r.tau:ℝ)
        trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ) (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) u v w)
    (account : labelledLower r v w z m≤score/sourceT) :
    0<score := by
  classical
  have mpos : 0<m := by linarith only [floor,Mm]
  have MQ := labelled_fit_is_above_mean v w z m q mpos hv0 hv hw0 hw hz hm he ⟨Q.1,Q.2.le⟩
  have mroof : m≤(0.91324:ℝ) := by
    simpa only [roof,Rat.cast_ofScientific] using MQ.trans Qr
  have mlt : m<1 := MQ.trans_lt Q.2
  have MS : sourceS≤m := by
    norm_num [sourceS] at floor ⊢
    exact floor.trans Mm
  have sqM := pow_le_pow_left₀ (by linarith only [floor] : 0≤(r.m:ℝ)) Mm 2
  have Rm := mul_le_mul_of_nonneg_right sqM (sq_nonneg (r.tau:ℝ))
  have Rad : m^2*(r.tau:ℝ)^2>trueDelta*0.09 := by linarith only [R,Rm]
  obtain ⟨x,p,XP,PS,PF,RC,E⟩ := actual_B5_outer_fitted_formula v w z m q score trueK trueDelta
    (r.tau:ℝ) (r.allowance:ℝ) hv0 hv hw0 hw hz MS mlt T Rad hm he account
  have P : p∈meanSimplex (fun j=>A0 (x j)) (A0 q) := ⟨fun j=>(XP j).2,PS,PF⟩
  have C : m*(∑ j,p j/x j)≤1 := by simpa only [div_eq_mul_inv] using RC
  have pos := exact_allowance136_finite_law_at_actual_mean r p x q m P (fun j=>(XP j).1)
    Q Qr floor Mm mroof Ea T eta D0 R coarse C H
  have E' : actualNormalizedFormula r p x q m≤score/(sourceT*m^2) := by
    unfold actualNormalizedFormula normalizedFormula normalizedTail
    rw [physical_offset_exact mpos mlt r.allowance]
    linear_combination E
  have D : 0<sourceT*m^2 := mul_pos (by norm_num [sourceT]) (pow_pos mpos 2)
  exact (by simpa only [zero_mul] using (lt_div_iff₀ D).1 (pos.trans_le E'))

end FranklV22YZLateS30ActualLabelledOuter
#print axioms FranklV22YZLateS30ActualLabelledOuter.original_allowance136_labelled_law
