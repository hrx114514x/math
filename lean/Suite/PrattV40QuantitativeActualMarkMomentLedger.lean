import Suite.PrattV40QuantitativeDigitMomentMarks
import Suite.PrattV40QuantitativeActualAllClockJointMass

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceClockPrimeTimes (R : Finset ℕ) (s J : ℕ) : Finset (ℕ×ℕ) :=
  R.product ((Finset.range J).image (fun j => s+j+1))

def sourceResidueSingleMass {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (C : Ω → ℕ) (p x : ℕ) : ℝ :=
  ∑ t ∈ G,ρ t*natResidueHit p x (C t)

theorem source_single_good_mark_ledger {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (C : Ω → ℕ) (p : ℕ) [NeZero p] (x : Fin p)
    (hx : x ∉ sourceSingleMarkDigits G p ρ C) :
    |sourceResidueSingleMass G ρ C p x.val-(∑ t ∈ G,ρ t)*(1/(p:ℝ))| ≤ (1/(p:ℝ))/4 := by
  apply le_of_not_gt
  intro ht
  apply hx
  apply (sourceSingleMarkDigits_mem G p ρ C x).mpr
  simpa only [sourceResidueSingleMass,div_div,mul_comm (p:ℝ) 4] using ht

theorem source_pair_good_mark_ledger {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (C D : Ω → ℕ) (p q : ℕ) [NeZero p] [NeZero q] (x : Fin p) (y : Fin q)
    (hx : (x,y) ∉ sourcePairMarkDigits G p q ρ C D) :
    |sourceFiniteJointMass G ρ C D p q x.val y.val-
      (1/(q:ℝ))*sourceResidueSingleMass G ρ C p x.val-
      (1/(p:ℝ))*sourceResidueSingleMass G ρ D q y.val+
      (∑ t ∈ G,ρ t)*(1/(p:ℝ))*(1/(q:ℝ))| ≤ (1/(p:ℝ))*(1/(q:ℝ)) := by
  apply le_of_not_gt
  intro ht
  apply hx
  apply (sourcePairMarkDigits_mem G p q ρ C D x y).mpr
  have he : ((1:ℝ)/p)*(1/q) = 1/((p:ℝ)*q) := by ring
  simpa only [sourceResidueSingleMass,sourceFiniteJointMass,he] using ht

#print axioms source_single_good_mark_ledger
#print axioms source_pair_good_mark_ledger
end
end QuantitativePratt
