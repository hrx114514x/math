import Suite.MatroidV10TotalCharge

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C Ω : Type} [Fintype E] [Fintype C] [Fintype Ω] [DecidableEq E]

/-- The exact Part II selected-pivot slot identity. It rests on the true
    finite law, each unit-mass slot meeting a sample at most once, and the
    same closure tests that define the blocking count. -/
theorem one_third_exact_pivot_identity
    (x : E → ℝ) (μ : Ω → ℝ) (select : Ω → Finset E) (τ : ℝ) (hτ : 0 < τ)
    (hNorm : ∑ o : Ω, μ o = 1)
    (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o) = x e / τ)
    (f : E) (slot : C → Finset E) (hunit : ∀ c, rankLoad x (slot c) = 1)
    (B : Ω → ℕ)
    (hB : ∀ o, (∑ c : C, ((slot c ∩ select o).card : ℝ)) = B o)
    (hSelected : ∀ o, f ∈ select o → B o = Fintype.card C) :
    (Fintype.card C : ℝ) - ((Fintype.card C : ℝ)-1)*x f =
      τ*(1+∑ o : Ω, μ o*(if f ∈ select o then 0 else (B o : ℝ)-1)) := by
  classical
  let k := (Fintype.card C : ℝ)
  have hSlot (c : C) : (∑ o : Ω, μ o * ((slot c ∩ select o).card : ℝ)) = 1/τ := by
    let g (e : E) : ℝ := if e ∈ slot c then 1 else 0
    have hh := weighted_marginal_identity x g μ select τ hm
    have hMass : (∑ e : E, g e*x e) = rankLoad x (slot c) := by
      simp only [g,ite_mul,one_mul,zero_mul]
      rw [← Finset.sum_filter,Finset.filter_univ_mem]
      rfl
    rw [hMass,hunit] at hh
    have hh' (o : Ω) : rankLoad g (select o) = ((slot c ∩ select o).card : ℝ) := by
      unfold rankLoad g
      rw [← Finset.sum_filter]
      have hF : (select o).filter (fun e => e ∈ slot c) = slot c ∩ select o := by
        ext e
        simp [and_comm]
      simp [hF,nsmul_eq_mul]
    simpa only [hh'] using hh
  have hExp : (∑ o : Ω, μ o * (B o : ℝ)) = k/τ := by
    simp_rw [← hB,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [hSlot,nsmul_eq_mul,k,div_eq_mul_inv]
  have hSplit (o : Ω) : (B o : ℝ) =
      1+(if f ∈ select o then k-1 else 0) +
      (if f ∈ select o then 0 else (B o : ℝ)-1) := by
    by_cases hf : f ∈ select o
    · simp [hf,hSelected o hf,k]
    · simp [hf]
  have hSel : (∑ o : Ω, μ o*(if f∈select o then k-1 else 0)) = (x f/τ)*(k-1) := by
    rw [← hm f,Finset.sum_mul,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : f∈select o <;> simp [h]
  have hExp' := hExp
  have hSumSplit : (∑ o : Ω, μ o * (B o : ℝ)) =
      (∑ o : Ω, μ o * (1+(if f ∈ select o then k-1 else 0) +
        (if f ∈ select o then 0 else (B o : ℝ)-1))) :=
    Finset.sum_congr rfl (fun o _ => congrArg (μ o * ·) (hSplit o))
  rw [hSumSplit] at hExp'
  simp only [mul_add,Finset.sum_add_distrib,mul_one] at hExp' 
  rw [hNorm,hSel] at hExp'
  have hτMul := congrArg (fun z : ℝ => z*τ) hExp'
  dsimp only at hτMul
  have h1 : (x f/τ)*(k-1)*τ = x f*(k-1) := by
    rw [mul_comm (x f/τ) (k-1),mul_assoc,div_mul_cancel₀ _ hτ.ne',mul_comm]
  rw [add_mul,add_mul,h1,div_mul_cancel₀ _ hτ.ne'] at hτMul
  change k-(k-1)*x f = _
  nlinarith only [hτMul]

#print axioms one_third_exact_pivot_identity
end
end MatroidBounds
