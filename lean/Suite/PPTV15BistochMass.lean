import Suite.PPTV15BistochDeficit

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

def sourceDeficitMass (m : ℕ) (d : Fin (m+1)→ℝ) (g : ℝ) (i j : Fin (m+1)) : ℝ :=
  (if i=j then d i-g else 0)+(if i=Fin.last m ∧ j=0 then g else 0)

theorem sourceDeficit_rows (m : ℕ) (d : Fin (m+1)→ℝ) (g : ℝ) (i : Fin (m+1)) :
    (∑ j, sourceDeficitMass m d g i j)=if i=Fin.last m then d i else d i-g := by
  unfold sourceDeficitMass
  rw [Finset.sum_add_distrib]
  have h : (∑ j : Fin (m+1), if i=j then d i-g else 0)=d i-g := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [h]
  by_cases e : i=Fin.last m
  · simp only [e,true_and,if_true]
    rw [Finset.sum_eq_single (0:Fin (m+1))]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · simp [e]

theorem sourceDeficit_columns (m : ℕ) (d : Fin (m+1)→ℝ) (g : ℝ) (j : Fin (m+1)) :
    (∑ i, sourceDeficitMass m d g i j)=if j=0 then d j else d j-g := by
  unfold sourceDeficitMass
  rw [Finset.sum_add_distrib]
  have h : (∑ i : Fin (m+1), if i=j then d i-g else 0)=d j-g := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [h]
  by_cases e : j=0
  · simp only [e,and_true,if_true]
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  · simp [e]

theorem sourceDeficit_nonneg (m : ℕ) (d : Fin (m+1)→ℝ) (g : ℝ)
    (hg : 0≤g) (hd : ∀ i, g≤d i) (i j : Fin (m+1)) :
    0≤sourceDeficitMass m d g i j := by
  unfold sourceDeficitMass
  split_ifs <;> linarith [hd i]

#print axioms sourceDeficit_rows
#print axioms sourceDeficit_columns
end
end LeanSuite.PPTSlot
