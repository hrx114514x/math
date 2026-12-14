import Suite.PrattV40QuantitativeBadEvent
import Suite.PrattV40QuantitativeMatchingProbability

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem uniform_filter_mass {Ω : Type*} [Fintype Ω] (L : Ω → Prop) [DecidablePred L] :
    (∑ _ ∈ Finset.univ.filter L, (1 : ℝ) / Fintype.card Ω) =
      (Nat.card {x : Ω // L x} : ℝ) / (Nat.card Ω : ℝ) := by
  classical
  have h : Nat.card {x : Ω // L x} = (Finset.univ.filter L).card := by
    let e : {x : Ω // L x} ≃ (Finset.univ.filter L : Finset Ω) :=
      { toFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
        invFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp only [h, Nat.card_eq_fintype_card, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Literal factorial probability bound for the bad vector defined
by a matching of k exceptional edges in the original prime grid. -/
theorem bad_matching_prime_grid_bound (P : Finset ℕ) (hp : ∀ p : P, 0 < p.val)
    (I : Finset (P × P)) (k : ℕ) (hI : ∀ e ∈ I, e.1 ≠ e.2)
    (L : ∀ e : P × P, Finset (Fin e.1.val × Fin e.2.val)) :
    let Ω := ∀ p : P, Fin p.val
    (Nat.card {f : Ω // ∃ S : Finset (P × P),
      (S ⊆ I ∧ S.card = k ∧ IsResidueMatching S) ∧
        ∀ e : S, (f e.val.1, f e.val.2) ∈ L e.val} : ℝ) /
      (Nat.card Ω : ℝ) ≤
        (∑ e ∈ I, ((L e).card : ℝ) / ((e.1.val : ℝ) * e.2.val)) ^ k /
          (k.factorial : ℝ) := by
  classical
  intro Ω
  let C := (I.powersetCard k).filter IsResidueMatching
  let A := fun e : P × P => ((L e).card : ℝ) / ((e.1.val : ℝ) * e.2.val)
  let T := fun S : Finset (P × P) =>
    (Finset.univ : Finset Ω).filter (fun f => ∀ e : S, (f e.val.1, f e.val.2) ∈ L e.val)
  have hu : C.biUnion T = (Finset.univ : Finset Ω).filter
      (fun f => ∃ S : Finset (P × P),
        (S ⊆ I ∧ S.card = k ∧ IsResidueMatching S) ∧
          ∀ e : S, (f e.val.1, f e.val.2) ∈ L e.val) := by
    ext f
    simp only [T, C, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, and_assoc]
  have h := factorial_bad_event_mass I C k T (fun _ => (1 : ℝ) / Fintype.card Ω) A
    (Finset.filter_subset _ _) (fun _ _ => by positivity) (fun _ _ => by positivity)
    (by
      intro S hS
      have hm := (Finset.mem_filter.mp hS).2
      have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
      have hne (e : S) := hI e.val (hsub e.property)
      have hp' := matching_prime_grid_probability P hp S hm hne (fun e => L e.val)
      rw [show (∑ x ∈ T S, (1 : ℝ) / Fintype.card Ω) =
        (Nat.card {f : Ω // ∀ e : S, (f e.val.1, f e.val.2) ∈ L e.val} : ℝ) /
          (Nat.card Ω : ℝ) from uniform_filter_mass _]
      rw [← Finset.prod_coe_sort]
      exact le_of_eq hp')
  rw [hu, uniform_filter_mass] at h
  exact h

#print axioms uniform_filter_mass
#print axioms bad_matching_prime_grid_bound
end
end QuantitativePratt
