import Suite.PrattV40QuantitativeDisjointBlocks

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem product_disjoint_block_test_probability {V I : Type*} [Fintype V] [Fintype I]
    (g : V → I) (A : V → Type*) [∀ v, Fintype (A v)]
    (B : ∀ i, Finset (∀ v : {v : V // g v = i}, A v.val)) :
    (Nat.card {f : ∀ v : V, A v // ∀ i, (regroup_coordinates g A f) i ∈ B i} : ℝ) /
      (Nat.card (∀ v : V, A v) : ℝ) =
      ∏ i : I, ((B i).card : ℝ) / (Nat.card (∀ v : {v : V // g v = i}, A v.val) : ℝ) := by
  classical
  have hden : Nat.card (∀ v : V, A v) =
      ∏ i : I, Nat.card (∀ v : {v : V // g v = i}, A v.val) := by
    rw [Nat.card_congr (regroup_coordinates g A), Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Nat.card_eq_fintype_card]
  rw [product_disjoint_block_test_count, hden, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

theorem matching_block_eval_bijective {α : Type*} (E : Finset (α × α))
    (hm : IsResidueMatching E) (A : α → Type*) (e : E) (he : e.val.1 ≠ e.val.2) :
    Function.Bijective (fun z : (∀ v : {v : α // matchingCoordinateBlock E v = some e}, A v.val) =>
      (z ⟨e.val.1,(matchingCoordinateBlock_iff E hm e e.val.1).2 (Or.inl rfl)⟩,
       z ⟨e.val.2,(matchingCoordinateBlock_iff E hm e e.val.2).2 (Or.inr rfl)⟩)) := by
  classical
  have h1 : matchingCoordinateBlock E e.val.1 = some e :=
    (matchingCoordinateBlock_iff E hm e e.val.1).2 (Or.inl rfl)
  have h2 : matchingCoordinateBlock E e.val.2 = some e :=
    (matchingCoordinateBlock_iff E hm e e.val.2).2 (Or.inr rfl)
  constructor
  · intro z z' hz
    funext v
    rcases v with ⟨v,hv⟩
    rcases (matchingCoordinateBlock_iff E hm e v).1 hv with hv' | hv'
    · subst v; exact congrArg Prod.fst hz
    · subst v; exact congrArg Prod.snd hz
  · intro t
    let z (v : {v : α // matchingCoordinateBlock E v = some e}) : A v.val :=
      if h : v.val = e.val.1 then h.symm ▸ t.1
      else
        ((matchingCoordinateBlock_iff E hm e v.val).1 v.property).resolve_left h |>.symm ▸ t.2
    refine ⟨z, ?_⟩
    apply Prod.ext
    · simp [z]
    · simp [z, he.symm]

/-- Actual independent product probability for all edges of a matching,
without treating any overlapping pair as independent. -/
theorem matching_uniform_residue_probability {α : Type*} [Fintype α]
    (E : Finset (α × α)) (hm : IsResidueMatching E) (A : α → Type*)
    [∀ v, Fintype (A v)] (he : ∀ e : E, e.val.1 ≠ e.val.2)
    (L : ∀ e : E, Finset (A e.val.1 × A e.val.2)) :
    (Nat.card {f : ∀ v : α, A v // ∀ e : E, (f e.val.1, f e.val.2) ∈ L e} : ℝ) /
      (Nat.card (∀ v : α, A v) : ℝ) =
      ∏ i : Option E, match i with
        | none => (Nat.card (∀ v : {v : α // matchingCoordinateBlock E v = none}, A v.val) : ℝ) /
            (Nat.card (∀ v : {v : α // matchingCoordinateBlock E v = none}, A v.val) : ℝ)
        | some e => ((L e).card : ℝ) / ((Fintype.card (A e.val.1) : ℝ) * Fintype.card (A e.val.2)) := by
  classical
  let g := matchingCoordinateBlock E
  let F (i : Option E) := ∀ v : {v : α // g v = i}, A v.val
  let eval (e : E) : F (some e) ≃ A e.val.1 × A e.val.2 :=
    Equiv.ofBijective _ (matching_block_eval_bijective E hm A e (he e))
  let C (i : Option E) : Finset (F i) :=
    match i with
    | none => Finset.univ
    | some e => (L e).map (eval e).symm.toEmbedding
  have hb (f : ∀ v, A v) : (∀ i, (regroup_coordinates g A f) i ∈ C i) ↔
      ∀ e : E, (f e.val.1, f e.val.2) ∈ L e := by
    have hi (e : E) :
        (regroup_coordinates g A f) (some e) ∈ C (some e) ↔
          (f e.val.1, f e.val.2) ∈ L e := by
      change (regroup_coordinates g A f) (some e) ∈
        (L e).map (eval e).symm.toEmbedding ↔ _
      rw [Finset.mem_map_equiv]
      rfl
    constructor
    · intro h e
      exact (hi e).mp (h (some e))
    · intro h i
      cases i with
      | none => exact Finset.mem_univ _
      | some e => exact (hi e).mpr (h e)
  have hc : Nat.card {f : ∀ v : α, A v // ∀ i, (regroup_coordinates g A f) i ∈ C i} =
      Nat.card {f : ∀ v : α, A v // ∀ e : E, (f e.val.1, f e.val.2) ∈ L e} :=
    Nat.card_congr (Equiv.subtypeEquivRight hb)
  rw [← hc, product_disjoint_block_test_probability g A C]
  apply Finset.prod_congr rfl
  intro i _
  cases i with
  | none =>
    simp [C, g, Nat.card_eq_fintype_card]
  | some e =>
    have hd : Nat.card (F (some e)) = Fintype.card (A e.val.1) * Fintype.card (A e.val.2) := by
      rw [Nat.card_congr (eval e), Nat.card_eq_fintype_card, Fintype.card_prod]
    change (((L e).map (eval e).symm.toEmbedding).card : ℝ) /
       (Nat.card (F (some e)) : ℝ) = _
    rw [Finset.card_map, hd, Nat.cast_mul]

/-- The exact edge probability factoring after removing the unmatched
block, whose event is certain under the uniform product. -/
theorem matching_uniform_residue_probability_product {α : Type*} [Fintype α]
    (E : Finset (α × α)) (hm : IsResidueMatching E) (A : α → Type*)
    [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    (he : ∀ e : E, e.val.1 ≠ e.val.2) (L : ∀ e : E, Finset (A e.val.1 × A e.val.2)) :
    (Nat.card {f : ∀ v : α, A v // ∀ e : E, (f e.val.1, f e.val.2) ∈ L e} : ℝ) /
      (Nat.card (∀ v : α, A v) : ℝ) =
      ∏ e : E, ((L e).card : ℝ) / ((Fintype.card (A e.val.1) : ℝ) * Fintype.card (A e.val.2)) := by
  classical
  rw [matching_uniform_residue_probability E hm A he L, Fintype.prod_option]
  have h : (0 : ℝ) <
      (Nat.card (∀ v : {v : α // matchingCoordinateBlock E v = none}, A v.val) : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_pos (α := ∀ v : {v : α // matchingCoordinateBlock E v = none}, A v.val))
  simp only [div_self h.ne', one_mul]

/-- The manuscript's exceptional residues are tested on ordinary prime
residue coordinates; each independent edge contributes exactly |L|/(pq). -/
theorem matching_prime_grid_probability (P : Finset ℕ) (hp : ∀ p : P, 0 < p.val)
    (E : Finset (P × P)) (hm : IsResidueMatching E)
    (he : ∀ e : E, e.val.1 ≠ e.val.2)
    (L : ∀ e : E, Finset (Fin e.val.1.val × Fin e.val.2.val)) :
    (Nat.card {f : ∀ p : P, Fin p.val // ∀ e : E, (f e.val.1, f e.val.2) ∈ L e} : ℝ) /
      (Nat.card (∀ p : P, Fin p.val) : ℝ) =
      ∏ e : E, ((L e).card : ℝ) / ((e.val.1.val : ℝ) * e.val.2.val) := by
  letI (p : P) : Nonempty (Fin p.val) := ⟨⟨0,hp p⟩⟩
  simpa only [Fintype.card_fin] using
    matching_uniform_residue_probability_product E hm (fun p : P => Fin p.val) he L

#print axioms matching_uniform_residue_probability_product
#print axioms matching_prime_grid_probability

#print axioms matching_uniform_residue_probability

#print axioms product_disjoint_block_test_probability
#print axioms matching_block_eval_bijective
end
end QuantitativePratt
