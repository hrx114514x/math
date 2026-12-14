import Suite.FranklV22YZLateS30PairToFinite
import Suite.FranklV22YZLateOuterBothAllowances
import Suite.FranklV22YZLateOuterMeanTransport
import Suite.FranklV22YZLateAllowance136TailCoverage

namespace FranklV22YZLateS30FinitePaidMean
open Real Set Finset
open scoped BigOperators
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateS30PairToFinite (siteLinear fitted_pairs_imply_finite_paid)
open FranklV22YZLateSizeBiasedTwoPoint (normalizedObjective)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset normalizedTail roof both_original_allowances_paid_on_entire_mean_interval)
open FranklV22YZLateOuterMeanTransport (normalizedFormula true_S30_normalized_lower_mean_transfer)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)

noncomputable def actualNormalizedFormula {I : Type*} [Fintype I]
    (r : Row) (p x : I→ℝ) (q m : ℝ) :=
  normalizedFormula p x q trueK (r.tau:ℝ) trueDelta r.allowance m

theorem remove_nonpositive_reciprocal_price {I : Type*} [Fintype I]
    (r : Row) (p x : I→ℝ) (q : ℝ)
    (P : p∈meanSimplex (fun i=>A0 (x i)) (A0 q))
    (eta : 0≤(r.eta:ℝ)) (cap : (r.m:ℝ)*(∑ i,p i/x i)≤1)
    (paid : 0<sourceΓ*(trueK-(r.tau:ℝ)^2)-offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2-(r.eta:ℝ)+
      normalizedObjective (indepWeight (r.m:ℝ)) x
        (fun i=>siteLinear sourceΓ (r.m:ℝ) trueK (r.tau:ℝ)
          trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ) (x i)) p) :
    0<actualNormalizedFormula r p x q (r.m:ℝ) := by
  let m : ℝ := (r.m:ℝ)
  let V (i : I) := twoBranch (x i/m) (A0 (x i*x i)-trueK) (r.tau:ℝ) 0.09 trueDelta m
  have L :
      (∑ i,p i*siteLinear sourceΓ m trueK (r.tau:ℝ) trueDelta (beta/m) (r.eta:ℝ) (x i))=
      sourceΓ*(∑ i,p i*V i)-(beta/m)*A0 q+(r.eta:ℝ)*m*(∑ i,p i/x i) := by
    calc
      _ = ∑ i,(sourceΓ*(p i*V i)-(beta/m)*(p i*A0 (x i))+
          (r.eta:ℝ)*m*(p i/x i)) := by
        apply sum_congr rfl
        intro i _
        unfold siteLinear V
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,P.2.2]
  unfold normalizedObjective at paid
  change 0<sourceΓ*(trueK-(r.tau:ℝ)^2)-offset r.allowance m/m^2-(r.eta:ℝ)+
    (indepWeight m*(∑ i,∑ j,p i*p j*A0 (x i*x j))+
      ∑ i,p i*siteLinear sourceΓ m trueK (r.tau:ℝ) trueDelta (beta/m) (r.eta:ℝ) (x i)) at paid
  rw [L] at paid
  unfold actualNormalizedFormula normalizedFormula normalizedTail
  change 0 < indepWeight m*(∑ i,∑ j,p i*p j*A0 (x i*x j))+
    sourceΓ*(trueK-(r.tau:ℝ)^2+∑ i,p i*V i)+
    (-beta*A0 q/m-offset r.allowance m/m^2)
  have H := mul_le_mul_of_nonneg_left cap eta
  linear_combination paid + H

theorem actual_allowance136_normalized_tail_mono {q : ℝ}
    (Q : q∈Ioo (0:ℝ) 1) (Qr : q≤(roof:ℝ)) :
    MonotoneOn (normalizedTail (0.00136:ℚ) q) (Icc (0.6112:ℝ) 0.91324) := by
  have D {t : ℝ} (T : t∈Icc (0.6112:ℝ) 0.91324) :
      ∃ d,HasDerivAt (normalizedTail (0.00136:ℚ) q) (d/t^3) t ∧ 0<d/t^3 := by
    obtain ⟨d,E,G⟩ := (both_original_allowances_paid_on_entire_mean_interval T.1 T.2 Q Qr).2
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

theorem exact_allowance136_finite_law_at_actual_mean {I : Type*} [Fintype I] [DecidableEq I]
    (r : Row) (p x : I→ℝ) (q m : ℝ)
    (P : p∈meanSimplex (fun i=>A0 (x i)) (A0 q))
    (X : ∀ i,x i∈Ioc (0:ℝ) 1)
    (Q : q∈Ioo (0:ℝ) 1) (Qr : q≤(roof:ℝ))
    (m0 : 0.6112≤(r.m:ℝ)) (Mm : (r.m:ℝ)≤m) (m1 : m≤0.91324)
    (Ea : r.allowance=(0.00136:ℚ)) (T : 0<(r.tau:ℝ)) (eta : 0≤(r.eta:ℝ))
    (D0 : 0≤trueDelta) (R : 0<(r.m:ℝ)^2*(r.tau:ℝ)^2-trueDelta*0.09)
    (coarse : coarseRowCheck r=true)
    (cap : m*(∑ i,p i/x i)≤1)
    (H : ∀ {u v w : ℝ}, 0<u → u≤v → v≤1 → w∈Icc (0:ℝ) 1 →
      w*A0 u+(1-w)*A0 v=A0 q →
      0<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK (r.tau:ℝ)
        trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ) (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) u v w) :
    0<actualNormalizedFormula r p x q m := by
  have i0 : (r.m:ℝ)∈Ioo (0:ℝ) 1 := ⟨by linarith only [m0],by linarith only [Mm,m1]⟩
  have im : m∈Ioo (0:ℝ) 1 := ⟨i0.1.trans_le Mm,by linarith only [m1]⟩
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound i0 coarse).1
  have sum0 : 0≤∑ i,p i/x i := Finset.sum_nonneg fun i _=>div_nonneg (P.1 i) (X i).1.le
  have cap0 := (mul_le_mul_of_nonneg_right Mm sum0).trans cap
  have paid := fitted_pairs_imply_finite_paid (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ) (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) q
    x p A X P H
  have f0 := remove_nonpositive_reciprocal_price r p x q P eta cap0 paid
  have tail : normalizedTail r.allowance q (r.m:ℝ)≤normalizedTail r.allowance q m := by
    rw [Ea]
    exact actual_allowance136_normalized_tail_mono Q Qr
      ⟨m0,Mm.trans m1⟩ ⟨m0.trans Mm,m1⟩ Mm
  exact f0.trans_le (true_S30_normalized_lower_mean_transfer p x q trueK (r.tau:ℝ) trueDelta
    (r.m:ℝ) m r.allowance i0 im Mm P.1 X T D0 R tail)

end FranklV22YZLateS30FinitePaidMean
#print axioms FranklV22YZLateS30FinitePaidMean.exact_allowance136_finite_law_at_actual_mean
