import Suite.PrattV40QuantitativeBadVertices

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- A cardinality threshold literally supplies the ordered-grid
vertex event used by the already proved factorial argument. -/
theorem source_many_marks_exact_event (P : Finset ℕ) (k : ℕ)
    (L : ∀ p : P, Finset (Fin p.val)) (x : ∀ p : P,Fin p.val) :
    k ≤ ((Finset.univ : Finset P).filter (fun p => x p ∈ L p)).card ↔
      ∃ S : Finset P, S.card = k ∧ ∀ p ∈ S,x p ∈ L p := by
  constructor
  · intro h
    obtain ⟨S,hS,hCard⟩ := Finset.exists_subset_card_eq h
    exact ⟨S,hCard,fun p hp => (Finset.mem_filter.mp (hS hp)).2⟩
  · rintro ⟨S,rfl,hS⟩
    exact Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS p hp⟩)

theorem source_prime_grid_vertex_threshold (P : Finset ℕ) (hp : ∀ p : P, 0 < p.val)
    (k : ℕ) (L : ∀ p : P, Finset (Fin p.val)) :
    let Ω := ∀ p : P,Fin p.val
    (Nat.card {x : Ω // k ≤ ((Finset.univ : Finset P).filter (fun p => x p ∈ L p)).card} : ℝ) /
      (Nat.card Ω : ℝ) ≤ (∑ p : P, ((L p).card:ℝ)/p.val)^k/(k.factorial:ℝ) := by
  intro Ω
  let e : {x : Ω // k ≤ ((Finset.univ : Finset P).filter (fun p => x p ∈ L p)).card} ≃
      {x : Ω // ∃ S : Finset P, S.card = k ∧ ∀ p ∈ S,x p ∈ L p} :=
     Equiv.subtypeEquivRight (source_many_marks_exact_event P k L)
  rw [Nat.card_congr e]
  exact bad_marked_vertex_grid_bound P hp k L

#print axioms source_many_marks_exact_event
#print axioms source_prime_grid_vertex_threshold
end
end QuantitativePratt
