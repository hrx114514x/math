import Suite.FranklV22YZExteriorHistoricalPhysicalSeedChain

namespace FranklV22YZExteriorHistoricalSeed
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {A : Type*} [Fintype A]

/-- Literal original paired predecessor words in the retained-original law. -/
def historicalOriginalHighPrefix {M j : ℕ} (H : A→Fin M→Bool) (i : ℕ)
    (z : (A×A)×(Fin j→A×A)) : (Fin M→Option Bool)×(Fin M→Option Bool) :=
  (fun l=>if l.val < i then some (H z.1.1 l) else none,
   fun l=>if l.val < i then some (H z.1.2 l) else none)

set_option maxHeartbeats 800000 in
theorem actual_original_past_entropy_preledger {M N j : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (J : j≠0)
    (d0 : (A×A)×(Fin j→A×A)) :
    let w := retainedSourceAndReturns p d H X j
    let u := historicalHighPoolAt (j:=j) H
    let U := fun z i=>retainedHighPoolBit (j:=j) H i z
    (∑ i∈range M,hc w (u i) (historicalOriginalHighPrefix H i)) ≤
      hObs w U + conditionalTC w U (historicalHighCountPrefix H M) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  have W : (∀ z,0≤w z) ∧ ∑ z,w z=1 := retained_original_and_returns_normalized p p0 p1 d H X j
  have Site (i : ℕ) :
      hc w (historicalHighPoolAt H i) (historicalOriginalHighPrefix H i) ≤
        hc w (historicalHighPoolAt H i) (historicalHighCountPrefix H i) := by
    apply conditional_entropy_of_refinement_le w W.1 W.2 _ _
      (fun z l=>do
        let a ← z.1 l
        let b ← z.2 l
        pure (countBit a b)) _ d0 _
    intro z
    funext l
    by_cases T : l.val < i <;> simp [historicalHighCountPrefix,historicalOriginalHighPrefix,T]
  exact (sum_le_sum (fun i _=>Site i)).trans (actual_physical_high_seed_entropy_chain p p0 p1 d H X J d0)

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_original_past_entropy_preledger
