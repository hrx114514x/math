import Suite.FKSPartitionUniform

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

def conditionalFiniteMean {A : Type} (S : Finset A) (f : A → ℝ) : ℝ :=
  (∑ a ∈ S,f a)/(S.card:ℝ)

theorem conditionalFiniteMean_mono {A : Type} (S : Finset A) (f g : A → ℝ)
    (H : ∀ a ∈ S, f a ≤ g a) : conditionalFiniteMean S f ≤ conditionalFiniteMean S g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum H) (Nat.cast_nonneg _)

theorem conditionalFiniteMean_const {A : Type} (S : Finset A) (hne : S.Nonempty) (c : ℝ) :
    conditionalFiniteMean S (fun _ => c) = c := by
  unfold conditionalFiniteMean
  rw [Finset.sum_const,nsmul_eq_mul]
  have H : (S.card:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hne))
  exact (div_eq_iff H).mpr (mul_comm _ _)

theorem conditionalFiniteMean_add {A : Type} (S : Finset A) (f g : A → ℝ) :
    conditionalFiniteMean S (fun a => f a+g a) = conditionalFiniteMean S f+conditionalFiniteMean S g := by
  simp only [conditionalFiniteMean,Finset.sum_add_distrib,add_div]

/-- Averaging two local finite sample spaces preserves the pair cost
bound even when both residuals depend on the fixed second matching.
Only the two tie-choice tuples are averaged here. -/
theorem conditional_two_means_bound {A B : Type} (S : Finset A) (T : Finset B)
    (hS : S.Nonempty) (hT : T.Nonempty) (f : A → ℝ) (g : B → ℝ) (ordinary budget : ℝ)
    (H : ∀ a ∈ S, ∀ b ∈ T, ordinary+f a+g b ≤ budget) :
    ordinary+conditionalFiniteMean S f+conditionalFiniteMean T g ≤ budget := by
  have hi (b : B) (hb : b ∈ T) :
      ordinary+conditionalFiniteMean S f+g b ≤ budget := by
    have H' := conditionalFiniteMean_mono S (fun a => ordinary+f a+g b) (fun _ => budget)
      (fun a ha => H a ha b hb)
    simpa only [conditionalFiniteMean_add,conditionalFiniteMean_const S hS] using H'
  have H' := conditionalFiniteMean_mono T (fun b => ordinary+conditionalFiniteMean S f+g b)
    (fun _ => budget) hi
  simpa only [conditionalFiniteMean_add,conditionalFiniteMean_const T hT] using H'

#print axioms conditional_two_means_bound
end
end FKS
