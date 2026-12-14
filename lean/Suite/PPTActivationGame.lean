import Mathlib.Tactic

namespace PPTActivationGame

/-- Alice gets a word, Bob gets a complete response table; the two identify
a losing answer pair precisely when each has returned the other's target. -/
def Loses {X A : Type*} (u : X) (f : X → A) (a : A) (v : X) : Prop :=
  a = f u ∧ v = u

/-- Every deterministic strategy for the stated game loses, without any
product/independence restriction on the response table. -/
theorem deterministic_loses {X A : Type*} (alice : X → A) (bob : (X → A) → X) :
    ∃ u f, Loses u f (alice u) (bob f) :=
  ⟨bob alice, alice, rfl, rfl⟩

/-- Contraposition behind the converse of activation: a pair of nonzero
local vectors activating an outcome at every question gives a deterministic
perfect strategy if no losing kernel product is active on that pair. -/
theorem active_local_perfect {X Y A B : Type*}
    (L : X → Y → A → B → Prop)
    (activeA : X → A → Prop) (activeB : Y → B → Prop)
    (hA : ∀ x, ∃ a, activeA x a) (hB : ∀ y, ∃ b, activeB y b)
    (h : ∀ x y a b, L x y a b → ¬ (activeA x a ∧ activeB y b)) :
    ∃ (f : X → A) (g : Y → B), ∀ x y, ¬ L x y (f x) (g y) := by
  choose f hf using hA
  choose g hg using hB
  exact ⟨f,g,fun x y hl => h x y (f x) (g y) hl ⟨hf x,hg y⟩⟩

theorem classical_not_perfect {X A : Type*}
    (h : ∃ alice : X → A, ∃ bob : (X → A) → X,
      ∀ u f, ¬ Loses u f (alice u) (bob f)) :
    False := by
  obtain ⟨alice,bob,h⟩ := h
  obtain ⟨u,f,hl⟩ := deterministic_loses alice bob
  exact h u f hl

/-- The numerical amplification is uniform over *all* deterministic tables;
the necessary exponent depends only on the base and the number of questions.
The previous operator inequality is a separate obligation. -/
theorem uniform_power_amplification {F : Type*} {r : ℕ} (hr : 0 < r)
    (base ε : ℝ) (hb₀ : 0 ≤ base) (hb₁ : base < 1) (he : 0 < ε)
    (size : ℕ → F → ℝ)
    (hbound : ∀ k f, size k f ^ r ≤ base ^ k) :
    ∃ k, ∀ f, size k f < ε := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (pow_pos he r) hb₁
  refine ⟨k,fun f => ?_⟩
  by_contra! h
  have hp := pow_le_pow_left₀ he.le h r
  linarith [hbound k f]

#print axioms deterministic_loses
#print axioms active_local_perfect
#print axioms uniform_power_amplification
end PPTActivationGame
