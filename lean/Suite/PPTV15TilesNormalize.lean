import Suite.PPTTiles
import Suite.PPTV15ContractionTrace
import Suite.PPTV15RationalHermitian
import Suite.PPTV15NormalizeTransition

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open PPTTiles
noncomputable section

def tilesAnchor : I→ℂ := Pi.single 0 1

def normalizedTilesQ : Matrix Basis Basis ℚ := (6/7:ℚ) • seed

def normalizedTilesC : Matrix Basis Basis ℂ := cplxRat normalizedTilesQ

theorem seed_marginal_00_rat :
    (∑ b : I, seed (0,b) (0,b)) = (7/6:ℚ) := by native_decide

theorem tilesAnchor_marginal :
    LeanSuite.GlueV10.form (bobMarginal seedC) tilesAnchor tilesAnchor = (7/6:ℂ) := by
  unfold tilesAnchor
  rw [diagonal_form_single]
  change (∑ b : I, ((seed (0,b) (0,b):ℚ):ℂ))=(7/6:ℂ)
  rw [← Rat.cast_sum,seed_marginal_00_rat]
  norm_num

theorem normalizedTiles_cast_expression :
    normalizedTilesC = (6/7:ℂ) • seedC := by
  ext i j
  change (((6/7:ℚ)*seed i j:ℚ):ℂ)=(6/7:ℂ)*((seed i j:ℚ):ℂ)
  push_cast
  rfl

theorem normalizedTiles_psd : normalizedTilesC.PosSemidef := by
  rw [normalizedTiles_cast_expression]
  convert LeanSuite.GlueV10.real_smul_psd ((6/7:ℝ)) (by norm_num) seedC_psd using 1 <;> push_cast <;> rfl

theorem normalizedTiles_anchor :
    LeanSuite.GlueV10.form (bobMarginal normalizedTilesC) tilesAnchor tilesAnchor=1 := by
  rw [normalizedTiles_cast_expression,bobMarginal_smul,LeanSuite.GlueV10.form_smulM,tilesAnchor_marginal]
  norm_num

theorem normalizedTiles_trace : normalizedTilesC.trace=(24/7:ℂ) := by
  rw [normalizedTiles_cast_expression,Matrix.trace_smul,smul_eq_mul,seedC_trace]
  ring

theorem normalizedTiles_kills (k : K) : normalizedTilesC*ᵥtileC k=0 := by
  rw [normalizedTiles_cast_expression,Matrix.smul_mulVec_assoc,seedC_kills,smul_zero]

theorem normalizedTiles_ppt : ptWord normalizedTilesC=normalizedTilesC ∧
    ptLabel normalizedTilesC=normalizedTilesC := by
  rw [normalizedTiles_cast_expression,ptWord_smul]
  have er : ptWord seedC=seedC := fixed_right
  have el : ptLabel seedC=seedC := fixed_left
  exact ⟨congrArg (fun M => (6/7:ℂ)•M) er,congrArg (fun M => (6/7:ℂ)•M) el⟩

#print axioms normalizedTiles_anchor
#print axioms normalizedTiles_ppt
end
end LeanSuite.PPTSlot
