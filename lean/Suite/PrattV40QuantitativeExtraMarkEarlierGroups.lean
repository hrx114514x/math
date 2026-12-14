import Suite.PrattV40QuantitativeCrossMarkCeiling
import Suite.PrattV40QuantitativeExtraMarkEnergyCharge

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceExtraMarkAt {I : Type*} (P : I → Type*) [∀ a,Fintype (P a)]
    (X : ∀ a,P a → Type*) {Q : Type*} (Y : Q → Type*) [∀ q,Fintype (Y q)]
    (S : ∀ a p q, Finset (X a p × Y q)) (x : ∀ a p,X a p) (u : I → ℝ)
    (a : I) (q : Q) : Finset (Y q) :=
  Finset.univ.filter (fun z => u a ≤ (((Finset.univ : Finset (P a)).filter
    (fun p => (x a p,z) ∈ S a p q)).card:ℝ))

/-- The exact extra-mark rule for all earlier groups, on an arbitrary
fixed earlier residue assignment. No law about those residues enters. -/
theorem source_literal_extra_mark_group_charge {I Q : Type*}
    (A : Finset I) (V : Finset Q) (P : I → Type*) [∀ a,Fintype (P a)]
    (X : ∀ a,P a → Type*) (Y : Q → Type*) [∀ q,Fintype (Y q)]
    (S : ∀ a p q, Finset (X a p × Y q)) (x : ∀ a p,X a p)
    (u : I → ℝ) (hu : ∀ a ∈ A,0 < u a) (hY : ∀ q ∈ V,0 < Fintype.card (Y q)) :
    (∑ q ∈ V, ((A.biUnion (fun a => sourceExtraMarkAt P X Y S x u a q)).card:ℝ) /
      Fintype.card (Y q)) ≤
      ∑ q ∈ V,∑ a ∈ A,(∑ p : P a,((S a p q).card:ℝ)/Fintype.card (Y q))/u a := by
  apply Finset.sum_le_sum
  intro q hq
  have H : ((A.biUnion (fun a => sourceExtraMarkAt P X Y S x u a q)).card:ℝ) ≤
      ∑ a ∈ A,((sourceExtraMarkAt P X Y S x u a q).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  apply (div_le_div_of_nonneg_right H (Nat.cast_nonneg _)).trans
  rw [Finset.sum_div]
  exact Finset.sum_le_sum (fun a ha => source_cross_mark_threshold_proportion
    (X a) Finset.univ (fun p => S a p q) (x a) (u a) (hu a ha) (hY q hq))

theorem actual_not_extra_marked_degree {I : Type*} (A : Finset I)
    (P : I → Type*) [∀ a,Fintype (P a)]
    (X : ∀ a,P a → Type*) {Q : Type*} (Y : Q → Type*) [∀ q,Fintype (Y q)]
    (S : ∀ a p q, Finset (X a p × Y q)) (x : ∀ a p,X a p) (u : I → ℝ)
    (q : Q) (z : Y q) (hz : z ∉ A.biUnion (fun a => sourceExtraMarkAt P X Y S x u a q)) :
    ∀ a ∈ A, (((Finset.univ : Finset (P a)).filter (fun p => (x a p,z) ∈ S a p q)).card:ℝ) < u a := by
  intro a ha
  apply lt_of_not_ge
  intro hd
  apply hz
  exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩

#print axioms source_literal_extra_mark_group_charge
#print axioms actual_not_extra_marked_degree
end
end QuantitativePratt
