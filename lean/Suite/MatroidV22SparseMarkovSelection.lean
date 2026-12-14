import Suite.MatroidV22SparseLiteralStabilityBudget

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {Ω I : Type} [Fintype Ω] [Fintype I]

/-- Simultaneous finite expectation selection, including zero bounds:
one positive-probability realization meets all nonnegative expected
cost bounds with factor |I|. This is slightly stronger than §11's
factor four for its three quantities. -/
theorem sparse_stability_simultaneous_expected_selection
    (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o) (hMass : ∑ o : Ω,μ o=1)
    (cost : I→Ω→ℝ) (hC : ∀ i o,0≤cost i o) (budget : I→ℝ) (hB : ∀ i,0≤budget i)
    (hExp : ∀ i,(∑ o : Ω,μ o*cost i o)≤budget i) :
    ∃ o,0<μ o ∧ ∀ i,cost i o≤(Fintype.card I:ℝ)*budget i := by
  classical
  let scaled (i : I) (o : Ω) := cost i o/budget i
  have hS (i : I) (o : Ω) : 0≤scaled i o := div_nonneg (hC i o) (hB i)
  have hZero (i : I) (o : Ω) (ho : 0<μ o) (hi : budget i=0) : cost i o=0 := by
    have hPos : 0≤μ o*cost i o := mul_nonneg (hμ o) (hC i o)
    have hL : μ o*cost i o≤∑ j : Ω,μ j*cost i j := by
      simpa using (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({o}:Finset Ω))
        (fun j _ _ => mul_nonneg (hμ j) (hC i j)))
    have hUp : μ o*cost i o≤0 := hL.trans ((hExp i).trans_eq hi)
    apply le_antisymm _ (hC i o)
    exact le_of_not_gt (fun hh => (not_lt_of_ge hUp) (mul_pos ho hh))
  have hScale (i : I) : (∑ o : Ω,μ o*scaled i o)≤1 := by
    by_cases hi : budget i=0
    · simp [scaled,hi]
    · have hb : 0<budget i := (hB i).lt_of_ne (Ne.symm hi)
      simp only [scaled,← mul_div_assoc,← Finset.sum_div]
      exact (div_le_iff₀ hb).mpr (by simpa using hExp i)
  let W (o : Ω) := ∑ i : I,scaled i o
  have hW : (∑ o : Ω,μ o*W o)≤Fintype.card I := by
    unfold W
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun i _ => hScale i)).trans_eq (by simp)
  have hHit : ∃ o,0<μ o ∧ W o≤Fintype.card I := by
    by_contra! hn
    have hE : (∑ o : Ω,μ o*(Fintype.card I:ℝ))=(Fintype.card I:ℝ) := by
      rw [← Finset.sum_mul,hMass,one_mul]
    have hex : ∃ o,0<μ o := by
      by_contra! hn
      have hZ : ∀ o,μ o=0 := fun o => le_antisymm (hn o) (hμ o)
      simp [hZ] at hMass
    obtain ⟨o,hO⟩ := hex
    have hLt := Finset.sum_lt_sum (s := (Finset.univ : Finset Ω)) (f := fun j => μ j*(Fintype.card I:ℝ)) (g := fun j => μ j*W j)
      (fun j _ => by
        by_cases h : 0<μ j
        · exact mul_le_mul_of_nonneg_left (hn j h).le (hμ j)
        · have hZ : μ j=0 := le_antisymm (le_of_not_gt h) (hμ j)
          simp [hZ])
      ⟨o,Finset.mem_univ _,mul_lt_mul_of_pos_left (hn o hO) hO⟩
    rw [hE] at hLt
    exact (not_lt_of_ge hW) hLt
  obtain ⟨o,ho,hw⟩ := hHit
  refine ⟨o,ho,?_⟩
  intro i
  by_cases hb : budget i=0
  · simp [hb,hZero i o ho hb]
  · have hp : 0<budget i := (hB i).lt_of_ne (Ne.symm hb)
    apply (div_le_iff₀ hp).mp
    have hh : scaled i o≤W o := by
      simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i}:Finset I))
        (fun j _ _ => hS j o)
    exact hh.trans hw

#print axioms sparse_stability_simultaneous_expected_selection
end
end MatroidBounds
