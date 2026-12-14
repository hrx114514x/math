import Suite.FranklS31ActualFittedFiniteLaw

namespace FranklS31ActualFittedLawPaidClosure
open Finset Set
open scoped BigOperators
open FranklS31ActualSmallTail FranklS31SevenSingleton FranklS31ActualCompactEndpointAssembly
open FranklS31InsideFittedBand FranklS31ActualTileReduction FranklS31FeatureGram
open FranklS31ActualFittedFiniteLaw (paidScore two_support_actual_law_bound)
open FranklS31ActualFeatureSeries (rateFeature pen)
open FranklS31TightRowOne (z m)
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22ShiftMomentConcavity (linearWeighted)
open FranklV22YZEarlyTangent (A0)
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def fl (j : Fin 7) : ℝ := (stripe j).fl
noncomputable def fh (j : Fin 7) : ℝ := (stripe j).fh
noncomputable def frCenter (j : Fin 7) : ℝ := centerQ j
noncomputable def xi (j : Fin 7) : ℝ := (stripe j).ξ
noncomputable def eta (j : Fin 7) : ℝ := constR (etaE j)
noncomputable def phi (j : Fin 7) (u : ℝ) := reciprocalPoly s31HighN (xi j) (u-frCenter j)
noncomputable def payMax (j : Fin 7) := max (phi j (fl j)) (phi j (fh j))
noncomputable def accountingFixed (j : Fin 7) (q : ℝ) :=
  constR (fixedE j)+constR βE*A0 q+eta j+payMax j
noncomputable def kernelSite (j : Fin 7) (x : ℝ) := actualSite j x + pen (x*x)
noncomputable def sourceSite (j : Fin 7) (x : ℝ) := kernelSite j x - eta j*constR m/x

noncomputable def unpricedOriginal (j : Fin 7) (x p : I→ℝ) (q : ℝ) : ℝ :=
  constR z*(accountingFixed j q+linearWeighted (fun i=>sourceSite j (x i)) p-penaltyPair x p)

theorem eta_nonnegative (j : Fin 7) : 0≤eta j := by
  fin_cases j <;> norm_num [eta,constR,etaE,stripe,FranklS31TightRowOne.C,FranklS31Directed.Expr.real]

private theorem positive_scale : 0<constR z := by change 0<z.real (FranklS31TailNumerics.tailEnv 0); rw [mass_eval]; norm_num

/-- The structural site-Gram identity connects the tested scaled two-atom
expression to the concave full finite expression on the actual labels. -/
theorem paid_identity (j : Fin 7) (x p : I→ℝ) (q : ℝ) (S : ∑ i,p i=1) :
    paidScore j x p q=
      constR z*(accountingFixed j q-eta j+
        flow x (fun i=>kernelSite j (x i)) p (frCenter j) (xi j) (fl j) (fh j)) := by
  have K := pair_gram_cancels_site x p S
  have E : linearWeighted (fun i=>kernelSite j (x i)) p =
      (∑ i,p i*actualSite j (x i))-(∑ i,p i*(-pen (x i*x i))) := by
    unfold linearWeighted kernelSite
    simp_rw [mul_add,mul_neg]
    rw [sum_add_distrib,sum_neg_distrib,sub_neg_eq_add]
  unfold paidScore flow accountingFixed payMax phi xi frCenter
  rw [E]
  congr 1
  linarith only [K]

/-- From verified original pairs to every *original*, uncorrected physical
law. The minimizer is not required to satisfy the feature tile or the
reciprocal constraint: both corrections are accounted on the input law. -/
theorem actual_s31_all_finite_laws_from_fitted_pairs
    (j : Fin 7) (x p : I→ℝ) (q : ℝ) (Q : q∈Icc (0.85248:ℝ) 0.8556)
    (X : ∀ i,x i∈Ioc (0:ℝ) 1)
    (P : p∈meanSimplex (fun i=>A0 (x i)) (A0 q))
    (FLo : fl j≤feature x p) (FHi : feature x p≤fh j)
    (Physical : constR m*(∑ i,p i/x i)≤1)
    (pairs : ∀ {a b : ℝ}, a∈Ioc (0:ℝ) 1 → b∈Ioc (0:ℝ) 1 → q∈Icc a b →
      -loss j≤actualPair j q a b-debit j) :
    -loss j≤unpricedOriginal j x p q-debit j := by
  classical
  obtain ⟨r,R,RC,M⟩ := actual_s31_two_original_labels x (fun i=>kernelSite j (x i)) p q
    (frCenter j) (xi j) (fl j) (fh j) X P
  have N := two_support_actual_law_bound j x r q Q X R RC pairs
  have B : paidScore j x r q≤paidScore j x p q := by
    rw [paid_identity j x r q R.2.1,paid_identity j x p q P.2.1]
    exact mul_le_mul_of_nonneg_left (add_le_add_left M _) positive_scale.le
  have H1 : linearWeighted (fun i=>kernelSite j (x i)) p =
      linearWeighted (fun i=>sourceSite j (x i)) p+eta j*constR m*(∑ i,p i/x i) := by
    unfold linearWeighted sourceSite
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun i _=>by ring)
  have H2 := reciprocal_physical_nonpos x p (eta j) (constR m) (eta_nonnegative j) Physical
  have H3 := actual_feature_tile_nonpos (fc:=frCenter j) (ξ:=xi j) FLo FHi
  have U : paidScore j x p q≤unpricedOriginal j x p q := by
    rw [paid_identity j x p q P.2.1]
    unfold unpricedOriginal flow
    rw [H1]
    apply mul_le_mul_of_nonneg_left _ positive_scale.le
    linarith only [H2,H3]
  exact N.trans (sub_le_sub_right (B.trans U) _)

end FranklS31ActualFittedLawPaidClosure
#print axioms FranklS31ActualFittedLawPaidClosure.actual_s31_all_finite_laws_from_fitted_pairs
