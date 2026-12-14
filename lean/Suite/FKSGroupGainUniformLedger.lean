import Suite.FKSGroupGainTwoSideCost

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

def gainUniformMean {α : Type} (I : Finset α) (F : α → ℝ) : ℝ :=
  (∑ i∈I,F i)/(I.card:ℝ)

theorem gain_uniform_mono {α : Type} (I : Finset α) {F G : α → ℝ}
    (H : ∀ i∈I,F i≤G i) : gainUniformMean I F≤gainUniformMean I G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum H) (Nat.cast_nonneg _)

theorem gain_uniform_const {α : Type} (I : Finset α) (hI : I.Nonempty) (x : ℝ) :
    gainUniformMean I (fun _=>x)=x := by
  have hC : (I.card:ℝ)≠0 := by exact_mod_cast hI.card_pos.ne'
  simp [gainUniformMean,nsmul_eq_mul,hC]

theorem gain_uniform_add {α : Type} (I : Finset α) (F G : α → ℝ) :
    gainUniformMean I (fun i=>F i+G i)=gainUniformMean I F+gainUniformMean I G := by
  simp only [gainUniformMean,Finset.sum_add_distrib,add_div]

theorem gain_uniform_sum {α β : Type} (I : Finset α) (J : Finset β) (F : α → β → ℝ) :
    gainUniformMean I (fun i=>∑ j∈J,F i j)=∑ j∈J,gainUniformMean I (fun i=>F i j) := by
  unfold gainUniformMean
  rw [Finset.sum_comm,Finset.sum_div]

theorem gain_uniform_upper_two {α β : Type} (I : Finset α) (J : Finset β)
    (hI : I.Nonempty) (hJ : J.Nonempty) (F : α → ℝ) (G : β → ℝ) (R U : ℝ)
    (H : ∀ i∈I,∀ j∈J,F i+G j+R≤U) :
    gainUniformMean I F+gainUniformMean J G+R≤U := by
  have Y (i : α) (hi : i∈I) : F i+gainUniformMean J G+R≤U := by
    have h := gain_uniform_mono J (H i hi)
    simpa only [gain_uniform_add,gain_uniform_const J hJ] using h
  have h := gain_uniform_mono I Y
  simpa only [gain_uniform_add,gain_uniform_const I hI] using h

#print axioms gain_uniform_upper_two
end
end FKS
