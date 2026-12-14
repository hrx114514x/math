import Suite.FKSGroupCapacityScore

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_law_score_equal_on_support (ed : E→Finset V) (b : V→ℕ)
    (price : E→ℝ) (M : ℝ) (p : Finset E→ℝ) (hp : CapacityLaw ed b p)
    (ht : ∀ m, CapacityMatching ed b m → capacityPrice price m≤M)
    (h : (∑ e,price e*marginal p e)=M)
    (m : Finset E) (hm : 0<p m) : capacityPrice price m=M := by
  classical
  have H (s : Finset E) : p s*capacityPrice price s≤p s*M := by
    by_cases h0 : p s=0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left
        (ht _ (hp.2.2 _ (lt_of_le_of_ne (hp.1 s) (Ne.symm h0)))) (hp.1 s)
  apply le_antisymm (ht _ (hp.2.2 _ hm))
  by_contra! hb
  have HS := Finset.sum_lt_sum (s:=(Finset.univ : Finset (Finset E))) (fun s _ => H s)
    ⟨m,Finset.mem_univ _,mul_lt_mul_of_pos_left hb hm⟩
  rw [capacity_price_expectation,h,← Finset.sum_mul,hp.2.1,one_mul] at HS
  exact (lt_irrefl _) HS

theorem capacity_law_positive_mass_exists (ed : E→Finset V) (b : V→ℕ)
    (p : Finset E→ℝ) (hp : CapacityLaw ed b p) : ∃ m,0<p m := by
  by_contra! H
  have Hz (m : Finset E) : p m=0 := le_antisymm (H m) (hp.1 m)
  have HE := hp.2.1
  simp [Hz] at HE

#print axioms capacity_law_score_equal_on_support
end
end FKS
