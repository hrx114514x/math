import Suite.PrattV40QuantitativeTargetDigits
import Suite.PrattV40QuantitativeBadVertices

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

theorem card_filter_univ_eq_nat_card_subtype {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) [DecidablePred E] :
    ((Finset.univ : Finset Ω).filter E).card = Nat.card {t : Ω // E t} := by
  let e : {t : Ω // E t} ≃ ((Finset.univ : Finset Ω).filter E : Finset Ω) :=
    { toFun := fun f => ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩⟩
      invFun := fun f => ⟨f.val,(Finset.mem_filter.mp f.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- Union of the three actual bad-vector predicates in the full prime
grid. Separate factorial bounds can be plugged directly into the
three probability budgets. -/
theorem actual_bad_grid_three_union_proportion (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p)
    (A B C : TargetDigitGrid P → Prop)
    (r₁ r₂ r₃ : ℝ)
    (hA : (Nat.card {t : TargetDigitGrid P // A t}:ℝ) / Nat.card (TargetDigitGrid P) ≤ r₁)
    (hB : (Nat.card {t : TargetDigitGrid P // B t}:ℝ) / Nat.card (TargetDigitGrid P) ≤ r₂)
    (hC : (Nat.card {t : TargetDigitGrid P // C t}:ℝ) / Nat.card (TargetDigitGrid P) ≤ r₃) :
    (Nat.card {t : TargetDigitGrid P // A t ∨ B t ∨ C t}:ℝ) ≤
      ((∏ p ∈ P,p:ℕ):ℝ)*(r₁+r₂+r₃) := by
  let Ω := TargetDigitGrid P
  letI : Fintype Ω := inferInstanceAs (Fintype (∀ p : P, Fin p.val))
  let F (E : Ω → Prop) : Finset Ω := (Finset.univ : Finset Ω).filter E
  have hF (E : Ω → Prop) : (F E).card = Nat.card {t : Ω // E t} :=
    card_filter_univ_eq_nat_card_subtype E
  let Q := ∏ p ∈ P,p
  have hQ : (0:ℝ) < Q := by exact_mod_cast Finset.prod_pos hp
  have hQ': Nat.card Ω = Q := targetDigitGrid_card P
  have hEq : F (fun t => A t ∨ B t ∨ C t) = F A ∪ (F B ∪ F C) := by
    ext t
    simp [F]
  rw [← hF, hEq]
  have hAb : (Nat.card {t : Ω // A t}:ℝ) ≤ r₁*(Q:ℝ) := by
    apply (div_le_iff₀ hQ).mp
    rw [← hQ']
    exact hA
  have hBb : (Nat.card {t : Ω // B t}:ℝ) ≤ r₂*(Q:ℝ) := by
    apply (div_le_iff₀ hQ).mp
    rw [← hQ']
    exact hB
  have hCb : (Nat.card {t : Ω // C t}:ℝ) ≤ r₃*(Q:ℝ) := by
    apply (div_le_iff₀ hQ).mp
    rw [← hQ']
    exact hC
  have hc := (Finset.card_union_le (F A) (F B ∪ F C)).trans
    (Nat.add_le_add_left (Finset.card_union_le (F B) (F C)) _)
  have hh : ((F A ∪ (F B ∪ F C)).card:ℝ) ≤
      (Nat.card {t : Ω // A t}:ℝ) + ((Nat.card {t : Ω // B t}:ℝ)+(Nat.card {t : Ω // C t}:ℝ)) := by
    rw [← hF A,← hF B,← hF C]
    exact_mod_cast hc
  exact hh.trans (by linarith)

#print axioms actual_bad_grid_three_union_proportion
end
end QuantitativePratt

