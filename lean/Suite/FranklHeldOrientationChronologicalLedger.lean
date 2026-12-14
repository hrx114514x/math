import Suite.FranklHeldOrientationChronologicalTC

namespace FranklHeldOrientationChronologicalLedger
open scoped BigOperators
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorHeldReference FranklV22YZExteriorHistoricalSeed
open FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre FranklV22YZExteriorS4IStar
open FranklHeldOrientationChronologicalTC
noncomputable section
local notation "GKL" => FranklV22YZEndpointGibbs.KL
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {A : Type*} [Fintype A]

theorem actual_historical_terminal_count_TC {M N j : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) :
    let w := retainedSourceAndReturns p d H X j
    let U := fun z i=>retainedHighPoolBit H i z
    conditionalTC w U (historicalHighCountPrefix H M) =
      conditionalTC w U (actualSourceHighCount H ∘ Prod.fst) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let U := fun z i=>retainedHighPoolBit (j:=j) H i z
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let K := historicalHighCountPrefix (j:=j) H M
  let f (z : Fin M→Fin 3) (i : Fin M) := some (z i)
  let g (z : Fin M→Option (Fin 3)) (i : Fin M) := (z i).getD 0
  have L : K=f ∘ o := by funext z i; simp [K,f,o,historicalHighCountPrefix,actualSourceHighCount,i.isLt]
  have Q : o=g ∘ K := by funext z i; simp [K,g,o,historicalHighCountPrefix,actualSourceHighCount,i.isLt]
  have w0 := (retained_original_and_returns_normalized p p0 p1 d H X j).1
  change conditionalTC w U K = conditionalTC w U o
  unfold conditionalTC
  have E (i : Fin M) : hc w (fun z=>U z i) K = hc w (fun z=>U z i) o :=
    conditionally_relabelled_entropy w w0 _ K o g f Q L
  rw [conditionally_relabelled_entropy w w0 U K o g f Q L]
  simp_rw [E]

theorem actual_chronological_held_KL_ledger {M N j : ℕ} (J : 2^j=4∨2^j=8)
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (df : (A×A)×(Fin j→A×A))
    (pRef : Fin M→ℝ) (R : ∀ i,pRef i∈Set.Ioo (0:ℝ) 1) (dRef : Fin M→Bool×Bool) :
    let w := retainedSourceAndReturns p d H X j
    let U := fun z i=>retainedHighPoolBit H i z
    let o := actualSourceHighCount H ∘ Prod.fst
    (∑ i∈range M,hc w (historicalHighPoolAt H i) (historicalOriginalHighPrefix H i)) ≤
      hObs w U + (heldOrientationExponent (2^j)/(2^j:ℝ)) *
        ∑ v,commonMass w o v * GKL (actualHeldHighLaw p d H X v df) (heldReturnReference j pRef v dRef) := by
  have j0 : j≠0 := by intro h; subst j; norm_num at J
  have H1 := actual_original_past_entropy_preledger p p0 p1 d H X j0 df
  have H2 := actual_held_weighted_TC_KL_budget J p p0 p1 d H X df pRef R dRef
  dsimp only at H1 H2 ⊢
  rw [actual_historical_terminal_count_TC p p0 p1 d H X] at H1
  exact H1.trans (add_le_add_left H2 _)

end
end FranklHeldOrientationChronologicalLedger
#print axioms FranklHeldOrientationChronologicalLedger.actual_chronological_held_KL_ledger

