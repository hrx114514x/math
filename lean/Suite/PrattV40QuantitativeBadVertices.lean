import Suite.PrattV40QuantitativeBadPrimeGrid

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem uniform_vertex_test_probability (P : Finset ℕ) (hp : ∀ p : P, 0 < p.val)
    (S : Finset P) (L : ∀ p : P, Finset (Fin p.val)) :
    (Nat.card {f : ∀ p : P, Fin p.val // ∀ p ∈ S, f p ∈ L p} : ℝ) /
      (Nat.card (∀ p : P, Fin p.val) : ℝ) =
      ∏ p ∈ S, ((L p).card : ℝ) / (p.val : ℝ) := by
  classical
  let A (p : P) := Fin p.val
  let B (p : P) : Finset (A p) := if p ∈ S then L p else Finset.univ
  let e : {f : ∀ p : P, A p // ∀ p ∈ S, f p ∈ L p} ≃ (∀ p : P, B p) :=
    { toFun := fun f p => ⟨f.val p, by
        by_cases h : p ∈ S
        · simpa [B,h] using f.property p h
        · simp [B,h]⟩
      invFun := fun f => ⟨fun p => (f p).val, fun p hp => by
        simpa [B,hp] using (f p).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hB : Nat.card {f : ∀ p : P, Fin p.val // ∀ p ∈ S, f p ∈ L p} =
      ∏ p : P, (B p).card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_coe]
  rw [hB, Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  simp only [Fintype.card_fin]
  have hterm (p : P) :
      ((B p).card : ℝ) / p.val = if p ∈ S then ((L p).card : ℝ) / p.val else 1 := by
    by_cases h : p ∈ S
    · simp [B,h]
    · have hn : (p.val : ℝ) ≠ 0 := by exact_mod_cast (hp p).ne'
      simp [B,h,hn,A]
  simp_rw [hterm]
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp

theorem bad_marked_vertex_grid_bound (P : Finset ℕ) (hp : ∀ p : P, 0 < p.val)
    (k : ℕ) (L : ∀ p : P, Finset (Fin p.val)) :
    let Ω := ∀ p : P, Fin p.val
    (Nat.card {f : Ω // ∃ S : Finset P, S.card = k ∧ ∀ p ∈ S, f p ∈ L p} : ℝ) /
      (Nat.card Ω : ℝ) ≤
        (∑ p : P, ((L p).card : ℝ) / p.val) ^ k / (k.factorial : ℝ) := by
  classical
  intro Ω
  let I := (Finset.univ : Finset P)
  let C := I.powersetCard k
  let T := fun S : Finset P => (Finset.univ : Finset Ω).filter (fun f => ∀ p ∈ S, f p ∈ L p)
  have hu : C.biUnion T = (Finset.univ : Finset Ω).filter
      (fun f => ∃ S : Finset P, S.card = k ∧ ∀ p ∈ S, f p ∈ L p) := by
    ext f
    simp only [T,C,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard]
    constructor
    · rintro ⟨S,⟨_,h⟩,hs⟩
      exact ⟨S,h,hs⟩
    · rintro ⟨S,h,hs⟩
      exact ⟨S,⟨Finset.subset_univ _,h⟩,hs⟩
  have h := factorial_bad_event_mass I C k T (fun _ => (1 : ℝ) / Fintype.card Ω)
    (fun p => ((L p).card : ℝ) / p.val)
    (Finset.Subset.refl _) (fun _ _ => by positivity) (fun _ _ => by positivity)
    (by
      intro S _
      rw [show (∑ x ∈ T S, (1 : ℝ) / Fintype.card Ω) =
        (Nat.card {f : Ω // ∀ p ∈ S, f p ∈ L p} : ℝ) / (Nat.card Ω : ℝ)
        from uniform_filter_mass _]
      exact le_of_eq (uniform_vertex_test_probability P hp S L))
  rw [hu, uniform_filter_mass] at h
  exact h

#print axioms uniform_vertex_test_probability
#print axioms bad_marked_vertex_grid_bound
end
end QuantitativePratt
