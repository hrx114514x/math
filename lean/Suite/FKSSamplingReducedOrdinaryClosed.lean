import Suite.FKSSamplingReducedSupportOracleNonnegative
import Suite.FKSSamplingUnperturbedClosedStability

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Actual rational sampling and exact support compression on the
reduced positive basic, simple, rank-at-least-two instance. No
oracle stability or approximate optimization is supplied by the caller.
The bound is on the number of updates, not bit complexity. -/
theorem ordinary_sampling_reduced_exact :
    ∃ K : ℕ, ∃ C : ℝ, 0<C ∧ ∀ (ed : E → Finset V) (x : E → ℝ) (y : E → ℚ) (n : ℕ),
      2 ≤ n → E → V → Fintype.card E ≤ n →
      x ∈ ({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ →
      (∀ e,0<x e) → Function.Injective ed → (∀ e,2 ≤ (ed e).card) →
      Feasible ed x → (∀ i,(y i:ℝ)=edgeMass ed x i) →
      (∀ i,0 ≤ y i ∧ y i ≤ 1) → HasReducedSamplingGap ed x n →
      ∃ (steps : List (Finset E×ℕ)) (I : Type) (inst : Fintype I) (m : I → Finset E) (w : I → ℚ),
        (steps.length:ℝ) ≤ C*(n:ℝ)^K ∧
        @Fintype.card I inst ≤ Fintype.card E+1 ∧ (∀ i,Matching ed (m i)) ∧
        (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ ∀ e,(∑ i,if e∈m i then w i else 0)=y e := by
  obtain ⟨K,C,hC,HW⟩ := sampling_reduced_support_from_true_stability_nonnegative_prices
    (V:=V) (E:=E)
  refine ⟨K,C,hC,?_⟩
  intro ed x y n hn e₀ v₀ hnE hx hxp hInj hRank hFeas hY hy hGap
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have := hRank e; omega)
  apply HW ed x y n hn e₀ hnE hY hy hGap hne
  intro L hL h hh
  let R := actualListClip y L
  obtain ⟨hV,hMass,hM,_⟩ := actual_list_clip_properties ed L y hL.1 hL.2 (fun e=>(hy e).1)
  have hP := actual_sampling_list_is_law ed R hV hMass
  apply ordinary_sampling_stability_closed ed h x (actualSamplingListLaw R) n v₀
    hP (by omega) hnE hx hxp hInj hRank hFeas _ hh hne
  intro e
  rw [actual_sampling_list_law_marginal]
  change (listSampleMarginal e (actualListClip y L):ℝ) ≤ _
  rw [hM,Rat.cast_min,hY]
  exact min_le_left _ _

#print axioms ordinary_sampling_reduced_exact
end
end FKS
