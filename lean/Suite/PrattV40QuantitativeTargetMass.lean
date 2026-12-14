import Suite.PrattV40QuantitativeTraceMass
import Suite.PrattV40QuantitativeDecodeTargets
import Suite.PrattV40QuantitativeFiberMass

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

/-- Extend the finite-coordinate state to the predicate-indexed model
used for the original exact multiplier/offset decoding lemma. -/
def encodeFiniteState {P : Finset ℕ} (a : P → ℕ) (p : ℕ) : ℕ :=
  if h : p ∈ P then a ⟨p,h⟩ else 0

theorem normalized_trace_is_residue_word {P : Finset ℕ} {w : List ℕ}
    {z : P → ℕ} {s : List (P → ℕ)}
    (ht : NormalizedTrace P w z s) {a : P → ℕ} (ha : s.head? = some a)
    (hu : ∀ x ∈ s, ∀ p : P, ¬p.val ∣ x p)
    (hm : ∀ m ∈ w, 2 ≤ m ∧ ∀ p, p.Prime → p ∣ m → p ∈ P) :
    Pratt.ResidueWord (· ∈ P) (encodeFiniteState a) w (encodeFiniteState z) := by
  induction ht generalizing a with
  | nil z =>
    have haz : z = a := by simpa using ha
    subst a
    apply Pratt.ResidueWord.nil
    intro p hp
    simpa [encodeFiniteState, hp] using hu z (by simp) ⟨p,hp⟩
  | @cons ms z tail m a' q ha' step next ih =>
    have haz : a' = a := by simpa using ha
    subst a
    obtain ⟨h2, hs⟩ := hm m (by simp)
    apply Pratt.ResidueWord.cons (b := encodeFiniteState q) h2 hs
    · intro p hp
      simpa [encodeFiniteState, hp] using hu a' (by simp) ⟨p,hp⟩
    · intro p hp
      simpa [encodeFiniteState, hp] using step ⟨p,hp⟩
    · exact ih (a := q) rfl (fun x hx => hu x (List.mem_cons_of_mem _ hx))
        (fun k hk => hm k (List.mem_cons_of_mem _ hk))

/-- Literal finite smooth-kernel fixed-product target mass of the
manuscript, with only the original transition and exponent-one trace weights. -/
theorem normalized_trace_target_mass
    (P T : Finset ℕ) (M : ℕ) (a : P → ℕ) (v : ℕ → ℕ)
    (X : Finset (List ℕ × ((P → ℕ) × List (P → ℕ))))
    (hp : ∀ p ∈ P, p.Prime) (hT : T ⊆ P) (hM : 0 < M)
    (hX : ∀ x ∈ X, NormalizedTrace P x.1 x.2.1 x.2.2 ∧
      x.2.2.head? = some a ∧ (∀ p : P, 0 < x.2.1 p ∧ x.2.1 p < p.val) ∧
      (∀ z ∈ x.2.2, ∀ p : P, ¬p.val ∣ z p) ∧
      (∀ m ∈ x.1, 2 ≤ m ∧ ∀ p, p.Prime → p ∣ m → p ∈ P) ∧
      Pratt.wordMultiplier x.1 = M ∧
      (∀ p : P, p.val ∈ T → x.2.1 p ≡ v p.val [MOD p.val])) :
    (∑ _ ∈ X, (1 : ℝ) / M) ≤
      ((M : ℝ) / (∏ p ∈ T, p : ℕ) + 1) *
      (∏ p : P, (if p.val ∣ M then (p.val - 1 : ℕ) else 1) : ℕ) / (M : ℝ) := by
  classical
  let W := X.image Prod.fst
  have hf (w : List ℕ) (hw : w ∈ W) : ∃ t, (w,t) ∈ X := by
    obtain ⟨⟨w',t⟩,ht,he⟩ := Finset.mem_image.mp hw
    change w' = w at he
    exact ⟨t, he ▸ ht⟩
  let tOf (w : List ℕ) : (P → ℕ) × List (P → ℕ) :=
    if h : w ∈ W then (hf w h).choose else (a, [a])
  have htOf (w : List ℕ) (hw : w ∈ W) : (w,tOf w) ∈ X := by
    simpa only [tOf, dif_pos hw] using (hf w hw).choose_spec
  let D := ∏ p : P, if p.val ∣ M then p.val - 1 else 1
  have hd : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p h => (hp p (hT h)).pos)
  apply target_fiber_mass X Prod.fst (fun _ => (1 : ℝ) / M) M _ D hd hM
  · apply admissible_word_fixed_product_target_count W T M (· ∈ P)
      (encodeFiniteState a) v (fun w => encodeFiniteState (tOf w).1)
    · exact fun p h => ⟨hp p (hT h), hT h⟩
    · intro w hw
      obtain ⟨h1,h2,_,h4,h5,_,_⟩ := hX (w,tOf w) (htOf w hw)
      exact normalized_trace_is_residue_word h1 h2 h4 h5
    · exact fun w hw => (hX (w,tOf w) (htOf w hw)).2.2.2.2.2.1
    · intro w hw p h
      simpa [encodeFiniteState, hT h] using
        (hX (w,tOf w) (htOf w hw)).2.2.2.2.2.2 ⟨p,hT h⟩ h
  · intro w hw
    let U := X.filter (fun x => x.1 = w)
    let Y := U.image Prod.snd
    have hword : Pratt.wordMultiplier w = M :=
      (hX (w,tOf w) (htOf w hw)).2.2.2.2.2.1
    have hmass := normalized_trace_fixed_word_mass P w a Y (fun p => hp p p.property)
      (hword ▸ hM) (by
        intro y hy
        obtain ⟨⟨u,t⟩, ht, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hg, he⟩ := Finset.mem_filter.mp ht
        change u = w at he
        subst u
        obtain ⟨h1,h2,h3,_,_,_,_⟩ := hX (w,t) hg
        exact ⟨h1,h2,h3⟩)
    have hi : Set.InjOn Prod.snd (↑U : Set (List ℕ × ((P → ℕ) × List (P → ℕ)))) := by
      intro x hx y hy hxy
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
    rw [hword] at hmass
    have hcard : Y.card = U.card := Finset.card_image_of_injOn hi
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one_div, hcard, D] using hmass

#print axioms normalized_trace_target_mass

#print axioms normalized_trace_is_residue_word
end
end QuantitativePratt
