import Mathlib.Tactic

namespace Pratt

/-- The first k occupied indices, phrased without a maximum so k=0 is legal. -/
def prattLabelFirstPattern (O T : Finset ℕ) (k : ℕ) : Prop :=
  T ⊆ O ∧ T.card = k ∧ (∀ j ∈ T, ∀ i ∈ O, i ∉ T → j < i)

theorem pratt_label_first_pattern_unique (O T U : Finset ℕ) (k : ℕ)
    (hT : prattLabelFirstPattern O T k) (hU : prattLabelFirstPattern O U k) :
    T=U := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hT.2.1,hU.2.1])
  by_contra H
  obtain ⟨j,hj⟩:=Finset.sdiff_nonempty.mpr H
  obtain ⟨hjT,hjU⟩:=Finset.mem_sdiff.mp hj
  have hNot : ¬U⊆T := by
    intro HT
    have E : U=T := Finset.eq_of_subset_of_card_le HT (by rw [hT.2.1,hU.2.1])
    exact hjU (E.symm ▸ hjT)
  obtain ⟨i,hi⟩:=Finset.sdiff_nonempty.mpr hNot
  obtain ⟨hiU,hiT⟩:=Finset.mem_sdiff.mp hi
  exact Nat.lt_asymm (hT.2.2 j hjT i (hU.1 hiU) hiT) (hU.2.2 i hiU j (hT.1 hjT) hjU)

/-- Exact definition and uniqueness for the source's first k occupied bands. -/
theorem pratt_label_first_pattern_exists_iff (O : Finset ℕ) (k : ℕ) :
    (∃! T,prattLabelFirstPattern O T k) ↔ k≤O.card := by
  classical
  constructor
  · rintro ⟨T,hT,_⟩
    rw [←hT.2.1]
    exact Finset.card_le_card hT.1
  · intro hK
    obtain ⟨U,hUS,hUC⟩:=Finset.exists_subset_card_eq hK
    obtain ⟨T,hT,hMin⟩:=Finset.exists_min_image (O.powersetCard k) (fun S=>∑ i∈S,i)
      ⟨U,Finset.mem_powersetCard.mpr ⟨hUS,hUC⟩⟩
    obtain ⟨hTS,hTC⟩:=Finset.mem_powersetCard.mp hT
    have H : prattLabelFirstPattern O T k := by
      refine ⟨hTS,hTC,?_⟩
      intro j hj i hi hiT
      by_contra! HI
      have HJ : i<j := lt_of_le_of_ne HI (fun e=>hiT (e.symm ▸ hj))
      let TT := insert i (T.erase j)
      have hn : i∉T.erase j := fun h=>hiT (Finset.mem_of_mem_erase h)
      have hTT : TT∈O.powersetCard k := by
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro n hn
          rcases Finset.mem_insert.mp hn with rfl|hn
          · exact hi
          · exact hTS (Finset.mem_of_mem_erase hn)
        · rw [Finset.card_insert_of_not_mem hn,Finset.card_erase_add_one hj,hTC]
      have HH := hMin TT hTT
      change (∑ n∈T,n)≤∑ n∈insert i (T.erase j),n at HH
      rw [Finset.sum_insert hn] at HH
      have HX := Finset.sum_erase_add T id hj
      change (∑ n∈T.erase j,n)+j=(∑ n∈T,n) at HX
      omega
    exact ⟨T,H,fun U hU=>pratt_label_first_pattern_unique O U T k hU H⟩

#print axioms pratt_label_first_pattern_exists_iff
end Pratt
