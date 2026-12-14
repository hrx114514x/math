import Suite.GlueV12Complete

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]
local notation "Msrc" => Matrix (Option A × Option B) (Option A × Option B) ℂ
local notation "Mout" => M A A B B

/-- Original critical-birank corollary. A PPT-extreme seed at rank a+b−2
with a genuine product in its range yields a PPT-extreme matrix at rank
(2a−1)+(2b−1)−3, strictly below the new critical threshold. Both local
ranks and both global ranks are asserted for the actual output. -/
theorem threshold_product_glues_below
    (X : Msrc) (hX : X.PosSemidef) (hTX : (localPT X).PosSemidef)
    (he : localExtreme X) (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    (l : (marginalL X).PosDef) (r : (marginalR X).PosDef)
    (h₁ : X.rank = Fintype.card A+Fintype.card B)
    (h₂ : (localPT X).rank = Fintype.card A+Fintype.card B)
    (u : Option A → ℂ) (v : Option B → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : tensorVec u v ∈ LinearMap.range X.mulVecLin) :
    ∃ R : Mout, R.PosSemidef ∧ (aft R).PosSemidef ∧ R ≠ 0 ∧ coneExtreme R ∧
      (marginalL R).rank = 2*Fintype.card A+1 ∧
      (marginalR R).rank = 2*Fintype.card B+1 ∧
      R.rank = (marginalL R).rank+(marginalR R).rank-3 ∧
      (aft R).rank = R.rank := by
  have hrk : 1 < X.rank := by omega
  obtain ⟨Y₁,Y₂,_,_,_,_,_,_,d₁,d₂,_,_,ps,pst,ne,ex,br,bt,ld,rd⟩ :=
    glue_arbitrary_products X X hX hTX he hX hTX he hrk hrk l r l r u v u v hu hv hu hv h h
  exact ⟨_,ps,pst,ne,ex,by omega,by omega,by omega,by omega⟩

#print axioms threshold_product_glues_below
end LeanSuite.GlueV10
