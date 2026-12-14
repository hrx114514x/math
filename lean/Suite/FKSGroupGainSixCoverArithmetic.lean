import Suite.FKSSixVertexException

namespace FKS
open scoped BigOperators
noncomputable section
variable {S T : Type} [DecidableEq S] [DecidableEq T]

/-- Last exceptional small component of Section 8: a rejected two-edge
leaf f and its rejected neighbor g in a 3-by-3 tree cannot support two
fully used covering vertices. The geometric input is the original weight
inequality on every fully used coverer and the rank/tree degree facts. -/
theorem gain_no_two_fully_used_coverers
    (coverSide fully : Finset T) (nbr : T → Finset S) (f : S) (g : T)
    (sWeight : S → ℝ) (tWeight : T → ℝ) (τ σ : ℝ)
    (hτ : 0<τ) (hσ : σ≤1/1000)
    (hcard : coverSide.card = 3)
    (hsubset : fully ⊆ coverSide)
    (hg : g ∈ coverSide) (hfg : f ∈ nbr g)
    (hdegg : 2 ≤ (nbr g).card)
    (hunique : ∀ t ∈ coverSide, f ∈ nbr t → t = g)
    (hpos : ∀ t ∈ coverSide, (nbr t).Nonempty)
    (hdegree : (∑ t ∈ coverSide, (nbr t).card) = 5)
    (hfull : ∀ t ∈ fully, ∀ r ∈ nbr t, r ≠ f → sWeight r+(47/100)*τ < tWeight t)
    (hleaf : ∀ t ∈ coverSide, (nbr t).card = 1 → ∀ r ∈ nbr t, tWeight t ≤ sWeight r+2*σ*τ)
    (hf_rej : sWeight f < tWeight g/2)
    (hg_rej : ∀ r ∈ nbr g, (∑ s ∈ nbr g, sWeight s)-tWeight g > sWeight r/2) :
    fully.card ≤ 1 := by
  by_contra! H
  have hfullDeg (t : T) (ht : t ∈ fully) : 2 ≤ (nbr t).card := by
    by_contra! Ht
    obtain ⟨r,hr⟩ := hpos t (hsubset ht)
    have hc := Finset.card_pos.mpr (hpos t (hsubset ht))
    have heq : (nbr t).card = 1 := by omega
    have hrf : r ≠ f := by
      intro H'
      subst r
      have htg := hunique t (hsubset ht) hr
      subst t
      omega
    have HS := mul_le_mul_of_nonneg_right hσ hτ.le
    have HA := hfull t ht r hr hrf
    have HB := hleaf t (hsubset ht) heq r hr
    linarith only [HS,HA,HB,hτ]
  have hgfull : g ∈ fully := by
    by_contra hg0
    have hsub : insert g fully ⊆ coverSide := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hg
      · exact hsubset ht
    have hc : (insert g fully).card = fully.card+1 := Finset.card_insert_of_not_mem hg0
    have hh : (∑ t ∈ insert g fully, (2:ℕ)) ≤ ∑ t ∈ insert g fully, (nbr t).card := by
      apply Finset.sum_le_sum
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hdegg
      · exact hfullDeg t ht
    have HH := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => (nbr t).card)
      hsub (fun _ _ _ => Nat.zero_le _)
    change (∑ t ∈ insert g fully, (nbr t).card) ≤ (∑ t ∈ coverSide, (nbr t).card) at HH
    rw [hdegree] at HH
    simp [hc,nsmul_eq_mul] at hh
    omega
  have hCardErase : (fully.erase g).card = fully.card-1 :=
    Finset.card_erase_of_mem hgfull
  have hOther : (fully.erase g).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b,hb⟩ := hOther
  obtain ⟨hbg,hbf⟩ := Finset.mem_erase.mp hb
  have hThird : ∃ c ∈ coverSide, c ≠ g ∧ c ≠ b := by
    by_cases H' : ∃ c ∈ coverSide, c ≠ g ∧ c ≠ b
    · exact H'
    · exfalso
      have Hsub : coverSide ⊆ ({g,b} : Finset T) := by
        intro t ht
        by_cases htg : t = g
        · simp [htg]
        · by_cases htb : t = b
          · simp [htb]
          · exact (H' ⟨t,ht,htg,htb⟩).elim
      have Hc : coverSide.card ≤ 2 := (Finset.card_le_card Hsub).trans
        (by simp [hbg.symm])
      omega
  obtain ⟨c,hc,hcg,hcb⟩ := hThird
  have hsub : ({g,b,c} : Finset T) ⊆ coverSide := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hg
    · exact hsubset hbf
    · exact hc
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => (nbr t).card)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [hdegree] at hh
  have hnG : g ∉ ({b,c} : Finset T) := by simp [hbg.symm,hcg.symm]
  have hnB : b ∉ ({c} : Finset T) := by simp [hcb.symm]
  rw [Finset.sum_insert hnG,Finset.sum_insert hnB,Finset.sum_singleton] at hh
  have hcd := Finset.card_pos.mpr (hpos c hc)
  have hbd := hfullDeg b hbf
  have hG : (nbr g).card = 2 := by omega
  have hne : ((nbr g).erase f).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hfg,hG]
    decide
  obtain ⟨r,hr⟩ := hne
  obtain ⟨hrf,hrg⟩ := Finset.mem_erase.mp hr
  have hset : nbr g = {f,r} := by
    have hsub : ({f,r} : Finset S) ⊆ nbr g := by
      intro s hs
      have h : s = f ∨ s = r := by simpa using hs
      rcases h with rfl | rfl
      · exact hfg
      · exact hrg
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [hG,hrf.symm])).symm
  have hsum := hg_rej r hrg
  rw [hset,Finset.sum_insert (show f ∉ ({r} : Finset S) by simpa using hrf.symm),
      Finset.sum_singleton] at hsum
  linarith only [hfull g hgfull r hrg hrf,hf_rej,hsum,hτ]

#print axioms gain_no_two_fully_used_coverers
end
end FKS
