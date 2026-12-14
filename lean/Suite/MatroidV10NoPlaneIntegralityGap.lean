import Suite.MatroidV10NoPlaneAllRanks

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

/-- Original Part III no-plane, expressed directly as the weighted LP bound. A
    certificate of an integral upper bound bounds every fractional point
    by the exact improved factor, for arbitrary real weights. -/
theorem original_no_plane_integrality_gap {E C : Type}
    [Fintype E] [DecidableEq E] [Fintype C] [Nonempty C]
    (r : C → Finset E → ℕ)
    (h0 : ∀ c, r c ∅ = 0) (hCard : ∀ c F, r c F ≤ F.card)
    (hmono : ∀ c, ∀ ⦃F G⦄, F ⊆ G → r c F ≤ r c G)
    (hsub : ∀ c F G, r c (F ∪ G) + r c (F ∩ G) ≤ r c F + r c G)
    (hk : 4 ≤ Fintype.card C) (hNo : ¬HasFiniteProjectivePlane (Fintype.card C-1)) (x : E → ℝ) (hx : x ∈ commonRankSet r)
    (q : E → ℝ) (B : ℝ)
    (hOpt : ∀ S, commonRankIndependent r S → rankLoad q S ≤ B) :
    (∑ e : E, q e*x e) ≤ originalNoPlaneFactor (Fintype.card C : ℝ)*B := by
  classical
  let β := originalNoPlaneFactor (Fintype.card C : ℝ)
  have hk' : 4 ≤ (Fintype.card C : ℝ) := by exact_mod_cast hk
  have hb : 0 < β := originalNoPlaneFactor_pos _ hk'
  obtain ⟨p,hp,hm⟩ := original_no_plane_matroid_bound_all_ranks r h0 hCard hmono hsub hk hNo x hx
  have he : (∑ S : Finset E, p S * Critical.matchingScore q S) ≤ B := by
    have hS (S : Finset E) : p S * Critical.matchingScore q S ≤ p S * B := by
      by_cases h : 0 < p S
      · exact mul_le_mul_of_nonneg_left (hOpt S (hp.2.2 _ h)) (hp.1 _)
      · have hz : p S = 0 := le_antisymm (le_of_not_gt h) (hp.1 _)
        simp [hz]
    have hh := Finset.sum_le_sum (fun S (_ : S ∈ Finset.univ) => hS S)
    rwa [← Finset.sum_mul,hp.2.1,one_mul] at hh
  rw [Critical.mean_matchingScore] at he
  have hEq : Critical.objective q (Critical.marginal p) = (∑ e : E, q e*x e)/β := by
    unfold Critical.objective
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    rw [hm e,mul_div_assoc]
  rw [hEq] at he
  exact (div_le_iff₀ hb).mp he |>.trans (by rw [mul_comm])

#print axioms original_no_plane_integrality_gap
end
end MatroidBounds
