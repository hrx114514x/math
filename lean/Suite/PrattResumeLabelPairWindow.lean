import Suite.PrattResumeLabelPairDyadicSieve

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattLabelAffinePairWindow (X b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2*X)).filter (fun q=>q.Prime ∧ (b*q+1).Prime ∧ X<b*q+1 ∧ b*q+1≤2*X)

theorem pratt_label_pair_window_count (X b : ℕ) (hb : 0<b) :
    (prattLabelAffinePairWindow X b).card≤(prattLabelPrimePairDyad b (X/b)).card+2 := by
  let R := X/b
  have hr (q : ℕ) (hq : q∈prattLabelAffinePairWindow X b) : R≤q ∧ q≤2*R+1 := by
    obtain ⟨_,_,_,hLo,hHi⟩ := Finset.mem_filter.mp hq
    have H : b*q/ b=q := by rw [Nat.mul_comm,Nat.mul_div_cancel _ hb]
    have hQ : R≤q := by
      unfold R
      rw [←H]
      exact Nat.div_le_div_right (by omega)
    have hB : X<(R+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    have hB' : b*q<(2*R+2)*b := by
      have hB₂ : 2*X<2*((R+1)*b) := Nat.mul_lt_mul_of_pos_left hB (by decide)
      rw [show 2*((R+1)*b)=(2*R+2)*b by ring] at hB₂
      omega
    have hQ₂ : q<2*R+2 := by
      rw [Nat.mul_comm] at hB'
      exact Nat.lt_of_mul_lt_mul_right hB'
    exact ⟨hQ,by omega⟩
  have hsub : prattLabelAffinePairWindow X b⊆
      insert R (insert (2*R+1) (prattLabelPrimePairDyad b R)) := by
    intro q hq
    obtain ⟨hL,hR⟩ := hr q hq
    by_cases h₁ : q=R
    · subst q; exact Finset.mem_insert_self _ _
    by_cases h₂ : q=2*R+1
    · subst q; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    apply Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    obtain ⟨_,hp,hb',_⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hp,hb'⟩
  change (prattLabelAffinePairWindow X b).card≤(prattLabelPrimePairDyad b R).card+2
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (by have H := Finset.card_insert_le (2*R+1) (prattLabelPrimePairDyad b R); omega))

#print axioms pratt_label_pair_window_count
end
end Pratt
