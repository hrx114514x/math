import Suite.FranklV22YZExteriorHeldOrientationIndices
import Suite.FranklV22YZExteriorHistoricalActualForecast
import Suite.FranklV22YZExteriorS5ActualOrientationSymmetry

namespace FranklV22YZExteriorHeldReference
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorHistoricalSeed FranklV22YZExteriorS5ActualOrientationMix
open scoped BigOperators
open Classical
variable {A R : Type*} [Fintype A] [Fintype R]

def oneArmSwap (b : Bool) : (A×A) ≃ (A×A) :=
  if b then Equiv.prodComm A A else Equiv.refl _

def sourceReturnArmSwaps {j : ℕ} (s : Fin j→Bool) :
    ((A×A)×(Fin j→A×A)) ≃ ((A×A)×(Fin j→A×A)) :=
  (Equiv.refl (A×A)).prodCongr (Equiv.piCongrRight (fun b=>oneArmSwap (s b)))

def originalOrientedHighPool {M j : ℕ} (H : A→Fin M→Bool)
    (s : Fin j→Bool) (z : (A×A)×(Fin j→A×A)) (i : Fin M) : Bool :=
  decide (∃ b, (if s b then H (z.2 b).2 i else H (z.2 b).1 i)=true)

theorem original_high_pool_is_swapped_first {M j : ℕ} (H : A→Fin M→Bool)
    (s : Fin j→Bool) (z : (A×A)×(Fin j→A×A)) :
    originalOrientedHighPool H s z=(fun i=>retainedHighPoolBit H i (sourceReturnArmSwaps s z)) := by
  funext i
  unfold originalOrientedHighPool retainedHighPoolBit
  congr 1
  apply propext
  apply exists_congr
  intro b
  change ((if s b then H (z.2 b).2 i else H (z.2 b).1 i)=true) ↔
    H ((oneArmSwap (s b)) (z.2 b)).1 i=true
  cases B : s b <;> simp [B,oneArmSwap]

theorem actual_retained_source_pool_swaps_invariant {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (s : Fin j→Bool) (z : (A×A)×(Fin j→A×A)) :
    retainedSourceAndReturns p d H X j (sourceReturnArmSwaps s z)=
      retainedSourceAndReturns p d H X j z := by
  let w : A×A→ℝ := fun a=>p a.1*p a.2
  let rc := finiteReceipt H X
  change w z.1*(∏ b,commonLaw w rc d (rc z.1) ((oneArmSwap (s b)) (z.2 b)))=
    w z.1*(∏ b,commonLaw w rc d (rc z.1) (z.2 b))
  rcases eq_or_lt_of_le (mul_nonneg (p0 z.1.1) (p0 z.1.2) : 0≤w z.1) with Z|Z
  · have Z0 : w z.1=0 := Z.symm
    simp [Z0]
  · have O : 0<commonMass w rc (rc z.1) :=
      common_receipt_mass_positive_of_witness w (fun a=>mul_nonneg (p0 a.1) (p0 a.2)) rc z.1 Z
    congr 1
    apply prod_congr rfl
    intro b _
    cases B : s b
    · simp [B,oneArmSwap]
    · simpa [B,oneArmSwap] using actual_positive_receipt_swap p rc d (rc z.1) (physical_finiteReceipt_swap H X) O (z.2 b)

/-- All actual pooled high-word laws are the same even within a positive
cell of any observation of the original source pair, including exact K.
No claim of independence after conditioning on K is used. -/
theorem actual_held_all_orientation_marginals_equal {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (obs : A×A→R)
    (r : R) (s : Fin j→Bool) (df : (A×A)×(Fin j→A×A)) :
    let w := retainedSourceAndReturns p d H X j
    let o := obs ∘ Prod.fst
    0<commonMass w o r →
      categoryLaw w o df (originalOrientedHighPool H s) r=
        categoryLaw w o df (fun z i=>retainedHighPoolBit H i z) r := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := obs ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let e := sourceReturnArmSwaps (A:=A) s
  intro P
  have C (z : (A×A)×(Fin j→A×A)) : commonLaw w o df r (e z)=commonLaw w o df r z := by
    unfold commonLaw commonJoint
    rw [if_neg P.ne',if_neg P.ne']
    have O : o (e z)=o z := rfl
    have U : w (e z)=w z := actual_retained_source_pool_swaps_invariant p p0 d H X s z
    rw [O,U]
  funext g
  unfold categoryLaw oneReturnEvent
  conv_rhs => rw [←Equiv.sum_comp e]
  apply sum_congr rfl
  intro z _
  have O := original_high_pool_is_swapped_first H s z
  have G : (fun i=>retainedHighPoolBit H i (e z))=originalOrientedHighPool H s z := O.symm
  by_cases Z : originalOrientedHighPool H s z=g
  · have V := G.trans Z
    simp only [Z,V,if_true]
    exact (C z).symm
  · have V : (fun i=>retainedHighPoolBit H i (e z))≠g := fun V=>Z (G.symm.trans V)
    simp only [Z,V,if_false]

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_held_all_orientation_marginals_equal
