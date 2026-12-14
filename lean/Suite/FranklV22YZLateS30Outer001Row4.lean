import Suite.FranklV22YZLateS30Outer001DirectedAffine

namespace FranklV22YZLateS30Outer001Row4
open Real Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (check actual_normalized_formula_from_tile_check)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterMeanTransport (normalizedFormula)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyTangent (A0)

def tileCheck (D : Design) (i : ℕ) (slope intercept target : ℚ) (depth : ℕ) : Bool :=
  let Q := tileAt D i
  match build Q D.forced D.factor D.fee with
  | some r => check r Q slope intercept target depth
  | none => false

def rowCheck (D : Design) (slope intercept target : ℚ) (depth : ℕ) : Bool :=
  (List.range D.tiles).all (fun i=>tileCheck D i slope intercept target depth)

theorem rowCheck_some (D : Design) (slope intercept target : ℚ) (depth i : ℕ)
    (Hi : i<D.tiles) (H : rowCheck D slope intercept target depth=true) :
    ∃ r, build (tileAt D i) D.forced D.factor D.fee=some r ∧
      check r (tileAt D i) slope intercept target depth=true := by
  unfold rowCheck at H
  have E := (List.all_eq_true.mp H) i (List.mem_range.mpr Hi)
  dsimp only [tileCheck] at E
  cases Hr : build (tileAt D i) D.forced D.factor D.fee with
  | none => simp [Hr] at E
  | some r => exact ⟨r,rfl,by simpa only [Hr] using E⟩

theorem original_row4_all_24_directed_affine_checks : rowCheck row4 0.405 (-0.11) 0.05 12=true := by
  native_decide
#print axioms original_row4_all_24_directed_affine_checks

theorem original_row4_arbitrary_finite_fitted_tile {I : Type*} [Fintype I]
    (p x : I→ℝ) {q : ℝ} {i : ℕ} {r : Row} (Hi : i<row4.tiles)
    (HR : build (tileAt row4 i) row4.forced row4.factor row4.fee=some r)
    (HQ : Holds (tileAt row4 i) q)
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (Fit : ∑ i,p i*A0 (x i)=A0 q) (Cap : (r.m:ℝ)*(∑ i,p i*(x i)⁻¹)≤1) :
    (0.05:ℝ)<normalizedFormula p x q trueK (r.tau:ℝ) trueDelta r.allowance (r.m:ℝ) := by
  obtain ⟨r',Hr',H⟩ := rowCheck_some row4 0.405 (-0.11) 0.05 12 i Hi original_row4_all_24_directed_affine_checks
  have E : r'=r := Option.some.inj (Hr'.symm.trans HR)
  subst r'
  simpa only [Rat.cast_ofScientific] using actual_normalized_formula_from_tile_check r p x q
    0.405 (-0.11) 0.05 12 HQ P S X Fit Cap H


/-- The exact per-index certificates expected by the canonical original-history row consumer. -/
theorem original_row4_certificate (i : ℕ) (Hi : i<row4.tiles) :
    ∃ (r : Row) (slope intercept target : ℚ) (depth : ℕ),
      build (tileAt row4 i) row4.forced row4.factor row4.fee=some r ∧
      0≤(target:ℝ) ∧ check r (tileAt row4 i) slope intercept target depth=true := by
  obtain ⟨r,H,E⟩ := rowCheck_some row4 0.405 (-0.11) 0.05 12 i Hi original_row4_all_24_directed_affine_checks
  exact ⟨r,0.405,-0.11,0.05,12,H,by norm_num,E⟩
#print axioms original_row4_certificate

end FranklV22YZLateS30Outer001Row4
#print axioms FranklV22YZLateS30Outer001Row4.original_row4_arbitrary_finite_fitted_tile
