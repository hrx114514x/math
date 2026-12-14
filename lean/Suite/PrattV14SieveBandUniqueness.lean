import Suite.PrattV14Bonferroni

namespace Pratt
open scoped BigOperators
set_option maxHeartbeats 600000
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

def bandUnion (q : ι → Finset α) : Finset α := Finset.univ.biUnion q

theorem bandUnion_inter (B q : ι→Finset α) (hB : ∀ i j, i≠j → Disjoint (B i) (B j))
    (hq : ∀ i, q i ⊆ B i) (i : ι) :
    bandUnion q ∩ B i = q i := by
  ext x
  constructor
  · intro H
    obtain ⟨HX,Hi⟩ := Finset.mem_inter.mp H
    obtain ⟨j,_,Hq⟩ := Finset.mem_biUnion.mp HX
    by_cases hij : j=i
    · rwa [hij] at Hq
    · exact ((Finset.disjoint_left.mp (hB j i hij)) (hq j Hq) Hi).elim
  · intro H
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,H⟩,hq i H⟩

theorem bandUnion_inj (B q q' : ι→Finset α) (hB : ∀ i j, i≠j → Disjoint (B i) (B j))
    (hq : ∀ i, q i ⊆ B i) (hq' : ∀ i, q' i ⊆ B i) (H : bandUnion q=bandUnion q') :
    q=q' := by
  funext i
  rw [← bandUnion_inter B q hB hq i,← bandUnion_inter B q' hB hq' i,H]

theorem bandUnion_card (B q : ι→Finset α) (hB : ∀ i j, i≠j → Disjoint (B i) (B j))
    (hq : ∀ i, q i ⊆ B i) : (bandUnion q).card = ∑ i,(q i).card := by
  unfold bandUnion
  exact Finset.card_biUnion (fun i _ j _ hij => Disjoint.mono (hq i) (hq j) (hB i j hij))

/-- In a product of disjoint-band truncations, each squarefree set of
    primes is produced by at most one selection of band subsets, so its
    coefficient is exactly 0 or its unique sign, never amplified. -/
theorem disjointBand_coefficient_abs_le_one (B : ι→Finset α)
    (hB : ∀ i j, i≠j → Disjoint (B i) (B j))
    (choices : Finset (ι→Finset α)) (hQ : ∀ q∈choices,∀ i,q i⊆B i)
    (U : Finset α) :
    |∑ q∈choices,if bandUnion q=U then (-1:ℤ)^(∑ i,(q i).card) else 0|≤1 := by
  classical
  by_cases H : ∃ q∈choices, bandUnion q=U
  · obtain ⟨q,hq,hU⟩ := H
    rw [Finset.sum_eq_single_of_mem q hq]
    · rw [if_pos hU,abs_pow,abs_neg,abs_one,one_pow]
    · intro r hr hne
      have HN : bandUnion r≠U := fun HE =>
        hne (bandUnion_inj B r q hB (hQ r hr) (hQ q hq) (HE.trans hU.symm))
      simp [HN]
  · have HZ : (∑ q∈choices,if bandUnion q=U then (-1:ℤ)^(∑ i,(q i).card) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact if_neg (fun he => H ⟨q,hq,he⟩)
    rw [HZ,abs_zero]
    exact zero_le_one

#print axioms bandUnion_inj
#print axioms disjointBand_coefficient_abs_le_one
end Pratt
