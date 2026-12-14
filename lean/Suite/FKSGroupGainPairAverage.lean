import Suite.FKSGroupGainBlockerMoment

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I]

def gainPairAverage (p : I→ℝ) (f : I→I→ℝ) : ℝ :=
  ∑ s,p s*(∑ t,p t*f s t)

theorem gainPairAverage_add (p : I→ℝ) (f g : I→I→ℝ) :
    gainPairAverage p (fun s t => f s t+g s t)=gainPairAverage p f+gainPairAverage p g := by
  simp only [gainPairAverage,mul_add,Finset.sum_add_distrib]

theorem gainPairAverage_scale (p : I→ℝ) (f : I→I→ℝ) (a : ℝ) :
    gainPairAverage p (fun s t => a*f s t)=a*gainPairAverage p f := by
  unfold gainPairAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem gainPairAverage_swap (p : I→ℝ) (f : I→I→ℝ) :
    gainPairAverage p (fun s t => f t s)=gainPairAverage p f := by
  simp only [gainPairAverage,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem gainPairAverage_first (p : I→ℝ) (f : I→ℝ) (hP : ∑ i,p i=1) :
    gainPairAverage p (fun s _ => f s)=∑ s,p s*f s := by
  unfold gainPairAverage
  simp only [← Finset.sum_mul,hP,one_mul]

theorem gainPairAverage_second (p : I→ℝ) (f : I→ℝ) (hP : ∑ i,p i=1) :
    gainPairAverage p (fun _ t => f t)=∑ s,p s*f s := by
  rw [← gainPairAverage_swap]
  exact gainPairAverage_first p f hP

theorem gainPairAverage_mono_on_support (p : I→ℝ) (f g : I→I→ℝ) (hp : ∀ i,0≤p i)
    (h : ∀ s t,0<p s→0<p t→f s t≤g s t) :
    gainPairAverage p f≤gainPairAverage p g := by
  unfold gainPairAverage
  apply Finset.sum_le_sum
  intro s _
  by_cases HS : 0<p s
  · apply mul_le_mul_of_nonneg_left _ (hp s)
    apply Finset.sum_le_sum
    intro t _
    by_cases HT : 0<p t
    · exact mul_le_mul_of_nonneg_left (h s t HS HT) (hp t)
    · simp [le_antisymm (le_of_not_gt HT) (hp t)]
  · simp [le_antisymm (le_of_not_gt HS) (hp s)]

#print axioms gainPairAverage_mono_on_support
end
end FKS
