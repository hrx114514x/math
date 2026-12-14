import Suite.MatroidV10OneThirdIntegralityGap
import Suite.MatroidV10RigidityIntegralityGap

namespace MatroidBounds
open scoped BigOperators
noncomputable section

/-- Use the sharper of Parts II and III at each finite number of colors. -/
theorem original_best_certified_matroid_integrality_gap {E C : Type}
    [Fintype E] [DecidableEq E] [Fintype C] [Nonempty C]
    (r : C → Finset E → ℕ)
    (h0 : ∀ c, r c ∅ = 0) (hCard : ∀ c F, r c F ≤ F.card)
    (hmono : ∀ c, ∀ ⦃F G⦄, F ⊆ G → r c F ≤ r c G)
    (hsub : ∀ c F G, r c (F ∪ G) + r c (F ∩ G) ≤ r c F + r c G)
    (hk : 4 ≤ Fintype.card C) (x : E → ℝ) (hx : x ∈ commonRankSet r)
    (q : E → ℝ) (B : ℝ)
    (hOpt : ∀ S, commonRankIndependent r S → rankLoad q S ≤ B) :
    (∑ e : E, q e*x e) ≤
      min (originalOneThirdFactor (Fintype.card C : ℝ))
        (originalRigidityFactor (Fintype.card C : ℝ))*B := by
  by_cases h : originalOneThirdFactor (Fintype.card C : ℝ) ≤
      originalRigidityFactor (Fintype.card C : ℝ)
  · rw [min_eq_left h]
    exact original_one_third_integrality_gap r h0 hCard hmono hsub hk x hx q B hOpt
  · rw [min_eq_right (le_of_not_ge h)]
    exact original_rigidity_integrality_gap r h0 hCard hmono hsub hk x hx q B hOpt

#print axioms original_best_certified_matroid_integrality_gap
end
end MatroidBounds
