import Suite.FranklV22YZLateS30Outer001Row3PrefixTail
import Suite.FranklV22YZLateS30Outer001HybridRowAssembly

namespace FranklV22YZLateS30Outer001Row3PrefixJoin
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001Row3PrefixTail
open FranklV22YZLateS30Outer001TileParameters (admissible)
open FranklV22YZLateS30Outer001RowAssembly (actual_fitted_pairs_imply_positive_normalized_001_tile)
open FranklV22YZLateS30Outer001DirectedAffine (cutoff cutoffQ)
open FranklV22YZLateS30FinitePaidMean (actualNormalizedFormula)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZEarlyTangent (A0)

theorem fitted_sorted_rate_q_between {q x y w : ℝ}
    (Q : q∈Ioc (0:ℝ) 1) (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1)
    (O : x≤y) (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    q∈Icc x y := by
  have D : 0≤A0 x-A0 y := sub_nonneg.mpr (actual_A0_strict_closed.antitoneOn X Y O)
  have L : A0 y≤A0 q := by
    rw [←Fit]
    have E : w*A0 x+(1-w)*A0 y-A0 y=w*(A0 x-A0 y) := by ring
    exact sub_nonneg.mp (E.symm ▸ mul_nonneg W.1 D)
  have H : A0 q≤A0 x := by
    rw [←Fit]
    have E : A0 x-(w*A0 x+(1-w)*A0 y)=(1-w)*(A0 x-A0 y) := by ring
    exact sub_nonneg.mp (E.symm ▸ mul_nonneg (sub_nonneg.mpr W.2) D)
  refine ⟨le_of_not_gt (fun h=>not_lt_of_ge H (actual_A0_strict_closed Q X h)),?_⟩
  exact le_of_not_gt (fun h=>not_lt_of_ge L (actual_A0_strict_closed Y Q h))

theorem exact_prefix_tail_admissible {i : ℕ} {r : Row}
    (hi : i<20) (Hr : buildCell i=some r) : admissible r=true := by
  have H := (List.all_eq_true.mp original_all_twenty_tail_checks) i (List.mem_range.mpr hi)
  unfold priorTailCheck at H
  rw [Hr] at H
  exact (Bool.and_eq_true_iff.mp H).1

/-- The verified original prefix tail consumes every small fitted rate,
including the case where y is exactly the upper endpoint. For the
remaining compact part a concrete certificate will close this theorem. -/
theorem original_prefix_finite_from_actual_compact {I : Type*} [Fintype I]
    {i : ℕ} {r : Row} {q : ℝ} (hi : i<20) (Hr : buildCell i=some r)
    (Q0 : q∈Ioc (0:ℝ) 1) (Q : Holds (qCell i) q)
    (p x : I→ℝ) (P : ∀ j,0≤p j) (S : ∑ j,p j=1)
    (X : ∀ j,x j∈Ioc (0:ℝ) 1) (Fit : ∑ j,p j*A0 (x j)=A0 q)
    (CAP : (r.m:ℝ)*(∑ j,p j*(x j)⁻¹)≤1)
    (compact : ∀ {u v w : ℝ}, cutoff≤u → u≤q → q≤v → v≤1 →
      w∈Icc (0:ℝ) 1 → w*A0 u+(1-w)*A0 v=A0 q →
      0<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
        (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
        (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) u v w) :
    0<actualNormalizedFormula r p x q (r.m:ℝ) := by
  apply actual_fitted_pairs_imply_positive_normalized_001_tile r p x q
    (exact_prefix_tail_admissible hi Hr) P S X Fit CAP
  intro u v w U O V W F
  have U0 : u∈Ioc (0:ℝ) 1 := ⟨U,O.trans V⟩
  have V0 : v∈Ioc (0:ℝ) 1 := ⟨U.trans_le O,V⟩
  have B := fitted_sorted_rate_q_between Q0 U0 V0 O W F
  by_cases cut : u≤cutoff
  · have cut1 : cutoff<1 := by norm_num [cutoff,cutoffQ]
    exact (by norm_num : (0:ℝ)≤0.005).trans_lt
      (original_prefix_tail_actual hi Hr Q V0 B.2 ⟨U,cut.trans_lt cut1⟩ cut W F)
  · exact compact (le_of_lt (lt_of_not_ge cut)) B.1 B.2 V W F

end FranklV22YZLateS30Outer001Row3PrefixJoin
#print axioms FranklV22YZLateS30Outer001Row3PrefixJoin.original_prefix_finite_from_actual_compact
