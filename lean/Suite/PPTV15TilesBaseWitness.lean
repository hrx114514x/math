import Suite.PPTV15TilesPairZero
import Suite.PPTV15CoverWitness
import Suite.PPTV15WitnessSmallError

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open PPTTiles
noncomputable section

theorem tilesLeftLine_projection_fixes (k : K) (v : I→ℂ) (hv : v∈tilesLeftLine k) :
    tilesSideP true k*ᵥv=v := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_singleton.mp hv)
  have e : cplxRatBasis (tilesSideCol true k)*ᵥ(fun _ => a)=v := by
    rw [← ha]
    ext i
    simp [Matrix.mulVec,dotProduct,tilesSideCol,cplxRatBasis,cq,side,mul_comm]
  rw [← e]
  exact rationalProj_fixes_complex_span _ (tilesSideCol_inj true k) _

/-- The actual normalized rational Tiles base is nonseparable by the
same finite product-space witness used at later induction stages. -/
theorem normalizedTiles_nonseparable : ¬productSeparable normalizedTilesC := by
  intro hs
  obtain ⟨c,hc,hw⟩ := cover_gives_actual_separable_witness tilesLeftLine (tilesSideP true)
    (tilesSideP false) (tilesSideP_hermitian true) (tilesSideP_idempotent true)
    (tilesSideP_hermitian false) (tilesSideP_idempotent false)
    tilesLeftLine_projection_fixes tilesAnchor (fun y hy => tiles_seed_cover tilesAnchor y hy)
  have h := hw normalizedTilesC hs
  rw [anchor_matrix_expectation,normalizedTiles_anchor,Complex.one_re,mul_one] at h
  simp only [normalizedTiles_pair_trace_zero,Complex.zero_re,Finset.sum_const_zero] at h
  exact (not_le_of_gt hc) h

#print axioms tilesLeftLine_projection_fixes
#print axioms normalizedTiles_nonseparable
end
end LeanSuite.PPTSlot
