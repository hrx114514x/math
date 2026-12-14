import Suite.PrattResumeLabelMarkedRepeatDeviation

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

def prattLabelAllowedOmissions (C κ U : ℝ) (S T : Finset ℕ) (m : ℕ) : Prop :=
  ∀ i∈S, i∉T → ∀ p∈prattLabelBand C κ U i,¬p∣m

def prattLabelSmallAllowedSets (S : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter (fun T=>T.card<k)

theorem pratt_label_unmarked_allowed_iff (C κ U : ℝ) (S : Finset ℕ) (k m : ℕ) :
    (prattLabelOccupied C κ U S m).card<k ↔
      ∃ T∈prattLabelSmallAllowedSets S k,prattLabelAllowedOmissions C κ U S T m := by
  classical
  let O := prattLabelOccupied C κ U S m
  constructor
  · intro HC
    have HS : O⊆S := by intro i hi; exact (Finset.mem_filter.mp hi).1
    refine ⟨O,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr HS,HC⟩,?_⟩
    intro i hi hI p hp hD
    exact hI (Finset.mem_filter.mpr ⟨hi,⟨p,Finset.mem_filter.mpr ⟨hp,hD⟩⟩⟩)
  · rintro ⟨T,hT,hOmit⟩
    have HO : O⊆T := by
      intro i hi
      by_contra hNot
      obtain ⟨hiS,⟨p,hp⟩⟩:=Finset.mem_filter.mp hi
      obtain ⟨hp₁,hp₂⟩:=Finset.mem_filter.mp hp
      exact hOmit i hiS hNot p hp₁ hp₂
    exact (Finset.card_le_card HO).trans_lt (Finset.mem_filter.mp hT).2

theorem pratt_label_small_allowed_count (S : Finset ℕ) (k : ℕ) :
    (prattLabelSmallAllowedSets S k).card≤k*(S.card+1)^k := by
  let P := prattLabelSmallAllowedSets S k
  have E : P=(Finset.range k).biUnion (fun j=>S.powersetCard j) := by
    ext T
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp h
      exact Finset.mem_biUnion.mpr ⟨T.card,Finset.mem_range.mpr h₂,
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp h₁,rfl⟩⟩
    · intro h
      obtain ⟨j,hj,hT⟩:=Finset.mem_biUnion.mp h
      obtain ⟨h₁,h₂⟩:=Finset.mem_powersetCard.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h₁,h₂ ▸ Finset.mem_range.mp hj⟩
  rw [show prattLabelSmallAllowedSets S k=P from rfl,E]
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g:=fun _=>(S.card+1)^k) ?_).trans_eq (by simp))
  intro j hj
  rw [Finset.card_powersetCard]
  exact (Nat.choose_le_pow S.card j).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Finset.mem_range.mp hj).le))

#print axioms pratt_label_unmarked_allowed_iff
#print axioms pratt_label_small_allowed_count
end
end Pratt
