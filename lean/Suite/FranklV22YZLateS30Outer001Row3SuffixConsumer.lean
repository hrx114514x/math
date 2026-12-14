import Suite.FranklV22YZLateS30Outer001Row3Suffix

namespace FranklV22YZLateS30Outer001Row3SuffixConsumer
open FranklV22YZLateS30Outer001Row3Suffix
open Real Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (check actual_normalized_formula_from_tile_check)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterMeanTransport (normalizedFormula)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyTangent (A0)

theorem original_row3_suffix_certificate (i : ℕ) (L : 20 ≤ i) (U : i<row3.tiles) :
    ∃ r : Row, build (tileAt row3 i) row3.forced row3.factor row3.fee=some r ∧
      check r (tileAt row3 i) (coefficients i).1 (coefficients i).2 0.001 15=true := by
  have U₁ : i<34 := U
  have N : i-20∈List.range 14 := List.mem_range.mpr (by omega)
  have K := List.all_eq_true.mp original_row3_suffix_affine_checks (i-20) N
  have J : 20+(i-20)=i := by omega
  change tileCheck row3 (20+(i-20)) (coefficients (20+(i-20))).1 (coefficients (20+(i-20))).2 0.001 15=true at K
  rw [J] at K
  dsimp only [tileCheck] at K
  cases Hr : build (tileAt row3 i) row3.forced row3.factor row3.fee with
  | none => simp [Hr] at K
  | some r => exact ⟨r,rfl,by simpa only [Hr] using K⟩

theorem original_row3_suffix_finite {I : Type*} [Fintype I]
    (p x : I→ℝ) {q : ℝ} {i : ℕ} {r : Row} (L : 20 ≤ i) (U : i<row3.tiles)
    (HR : build (tileAt row3 i) row3.forced row3.factor row3.fee=some r)
    (HQ : Holds (tileAt row3 i) q)
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (FIT : ∑ i,p i*A0 (x i)=A0 q) (CAP : (r.m:ℝ)*(∑ i,p i*(x i)⁻¹)≤1) :
    0<normalizedFormula p x q trueK (r.tau:ℝ) trueDelta r.allowance (r.m:ℝ) := by
  obtain ⟨r',E,C⟩ := original_row3_suffix_certificate i L U
  have same : r'=r := Option.some.inj (E.symm.trans HR)
  subst r'
  refine (by norm_num : (0:ℝ)<((0.001:ℚ):ℝ)).trans ?_
  exact actual_normalized_formula_from_tile_check r p x q (coefficients i).1 (coefficients i).2
    0.001 15 HQ P S X FIT CAP C

#print axioms original_row3_suffix_finite

end FranklV22YZLateS30Outer001Row3SuffixConsumer
