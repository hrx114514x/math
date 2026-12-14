import Suite.FKSGroupCapacityGainPlane

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Independently delete the specified label with probability 1-r,
leaving every other exact marginal unchanged. -/
theorem matching_law_thin_ratio (ed : E→Finset V) (p : Finset E→ℝ) (hp : Law ed p)
    (f : E) (r : ℝ) (h0 : 0≤r) (h1 : r≤1) :
    ∃ q : Finset E→ℝ,Law ed q ∧
      ∀ e,marginal q e=if e=f then r*marginal p e else marginal p e := by
  classical
  let J := Finset E × Bool
  let sample (j : J) := if j.2 then j.1 else j.1.erase f
  let w (j : J) := (if j.2 then r else 1-r)*p j.1
  have hw (j : J) : 0≤w j := by
    unfold w
    exact mul_nonneg (by split <;> first | exact h0 | exact sub_nonneg.mpr h1) (hp.1 j.1)
  have hsum : ∑ j,w j=1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have HS (s : Finset E) : w (s,true)+w (s,false)=p s := by simp [w]; ring
    simp_rw [HS,hp.2.1]
  refine ⟨pushWeights sample w,pushWeights_law ed sample w hw hsum ?_,?_⟩
  · intro j hj
    have hpos : 0<p j.1 := by
      apply lt_of_le_of_ne (hp.1 j.1)
      intro hz
      simp [w,← hz] at hj
    have HM := hp.2.2 _ hpos
    unfold sample
    split
    · exact HM
    · intro a ha b hb hab
      exact HM a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
  · intro e
    rw [pushWeights_marginal,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    by_cases H : e=f
    · subst e
      rw [if_pos rfl,marginal,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      by_cases H : f∈m <;> simp [sample,w,H]
    · rw [if_neg H,marginal]
      apply Finset.sum_congr rfl
      intro m _
      by_cases HM : e∈m
      · simp [sample,w,Finset.mem_erase,H,HM]
        ring
      · simp [sample,w,Finset.mem_erase,H,HM]

/-- A law dominating nonnegative targets can be thinned to all exact
targets simultaneously, without introducing any nonmatching sample. -/
theorem matching_law_thin_to_targets (ed : E→Finset V) (p : Finset E→ℝ) (hp : Law ed p)
    (y : E→ℝ) (hY : ∀ e,0≤y e ∧ y e≤marginal p e) :
    ∃ q : Finset E→ℝ,Law ed q ∧ ∀ e,marginal q e=y e := by
  classical
  have H (S : Finset E) : ∃ q : Finset E→ℝ,Law ed q ∧
      ∀ e,marginal q e=if e∈S then y e else marginal p e := by
    induction S using Finset.induction_on with
    | empty => exact ⟨p,hp,fun e => by simp⟩
    | insert f S hF ih =>
      obtain ⟨q,hq,hqM⟩ := ih
      have hMf : marginal q f=marginal p f := by rw [hqM,if_neg hF]
      have hYf : y f≤marginal q f := hMf.symm ▸ (hY f).2
      by_cases hz : marginal q f=0
      · have hy0 : y f=0 := le_antisymm (hz ▸ hYf) (hY f).1
        refine ⟨q,hq,fun e => ?_⟩
        by_cases HE : e=f
        · subst e; simp [hz,hy0]
        · simpa [Finset.mem_insert,HE] using hqM e
      · have hpq : 0<marginal q f := lt_of_le_of_ne ((hY f).1.trans hYf) (Ne.symm hz)
        obtain ⟨q',hq',hM⟩ := matching_law_thin_ratio ed q hq f (y f/marginal q f)
          (div_nonneg (hY f).1 hpq.le) ((div_le_iff₀ hpq).mpr (by simpa using hYf))
        refine ⟨q',hq',fun e => ?_⟩
        rw [hM]
        by_cases HE : e=f
        · subst e
          simp [div_mul_cancel₀ _ hz]
        · rw [if_neg HE,hqM]
          simp [HE]
  obtain ⟨q,hq,hM⟩ := H Finset.univ
  exact ⟨q,hq,fun e => by simpa using hM e⟩

#print axioms matching_law_thin_to_targets
end
end FKS
