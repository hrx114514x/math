import Suite.MatroidV10OneThirdPivotIdentity

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E Ω : Type} [Fintype E] [Fintype Ω] [DecidableEq E]

/-- Sum the Part II simple-label slot identities against their actual
    finite marginals: each repeat is paid exactly once. -/
theorem one_third_simple_pivot_aggregate
    (x : E → ℝ) (P : Finset E) (μ : Ω → ℝ) (S : Ω → Finset E)
    (τ d : ℝ) (hτ : 0 < τ)
    (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ S o), μ o) = x e / τ)
    (B : Ω → E → ℕ)
    (hId : ∀ f ∈ P, d+1-d*x f =
      τ*(1+∑ o : Ω, μ o*(if f ∈ S o then 0 else (B o f : ℝ)-1))) :
    τ*(∑ o : Ω, μ o*(∑ f ∈ S o ∩ P, (1-d*x f))) =
      (τ-d)*rankLoad x P +
      τ*(∑ o : Ω, μ o*(∑ f ∈ P, x f*(if f∈S o then 0 else (B o f : ℝ)-1))) := by
  classical
  let g (e : E) := if e∈P then 1-d*x e else 0
  have hg (o : Ω) : rankLoad g (S o) = ∑ f ∈ S o ∩ P, (1-d*x f) := by
    unfold rankLoad g
    rw [← Finset.sum_filter]
    have hh : (S o).filter (fun f => f ∈ P) = S o ∩ P := by ext f; simp
    rw [hh]
  have hwg : (∑ e : E, g e*x e) = ∑ e ∈ P, (1-d*x e)*x e := by
    simp only [g,ite_mul,zero_mul]
    rw [← Finset.sum_filter,Finset.filter_univ_mem]
  have hh := weighted_marginal_identity x g μ S τ hm
  rw [hwg] at hh
  simp_rw [hg] at hh
  rw [hh,← mul_div_assoc,mul_div_cancel_left₀ _ hτ.ne']
  have hSum : (∑ o : Ω, μ o*(∑ f ∈ P, x f*(if f∈S o then 0 else (B o f : ℝ)-1))) =
      ∑ f ∈ P, x f*(∑ o : Ω, μ o*(if f∈S o then 0 else (B o f : ℝ)-1)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro o _
    ring
  -- Arrange the same summands on the right, then use the slot identity.
  unfold rankLoad
  rw [hSum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f hf
  have h := hId f hf
  have hh := congrArg (fun v : ℝ => v*x f) h
  dsimp only at hh
  linarith only [hh]

#print axioms one_third_simple_pivot_aggregate
end
end MatroidBounds
