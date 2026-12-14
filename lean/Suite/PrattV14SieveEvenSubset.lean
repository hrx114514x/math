import Suite.PrattV14Bonferroni

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {α : Type*} [DecidableEq α]

def boundedSieveSubsets (S : Finset α) (K : ℕ) : Finset (Finset α) :=
  S.powerset.filter (fun U => U.card≤K)

theorem boundedSieveSubsets_mem (S U : Finset α) (K : ℕ) :
    U∈boundedSieveSubsets S K ↔ U⊆S ∧ U.card≤K := by
  simp [boundedSieveSubsets]

theorem boundedSieveSubsets_biUnion (S : Finset α) (K : ℕ) :
    boundedSieveSubsets S K = (Finset.range (K+1)).biUnion (fun j=>S.powersetCard j) := by
  ext U
  rw [boundedSieveSubsets_mem,Finset.mem_biUnion]
  constructor
  · rintro ⟨hU,hK⟩
    exact ⟨U.card,Finset.mem_range.mpr (Nat.lt_succ_of_le hK),Finset.mem_powersetCard.mpr ⟨hU,rfl⟩⟩
  · rintro ⟨j,hj,hU⟩
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hU
    exact ⟨hsub,hcard ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hj)⟩

theorem boundedSieveSubsets_filter (S : Finset α) (A : α→Prop) [DecidablePred A] (K : ℕ) :
    (boundedSieveSubsets S K).filter (fun U => ∀ x∈U,A x) =
      boundedSieveSubsets (S.filter A) K := by
  classical
  ext U
  simp only [Finset.mem_filter,boundedSieveSubsets_mem]
  constructor
  · rintro ⟨⟨hs,hk⟩,hA⟩
    exact ⟨fun x hx=>Finset.mem_filter.mpr ⟨hs hx,hA x hx⟩,hk⟩
  · rintro ⟨hs,hk⟩
    exact ⟨⟨fun x hx=>(Finset.mem_filter.mp (hs hx)).1,hk⟩,fun x hx=>(Finset.mem_filter.mp (hs hx)).2⟩

/-- The checked even inclusion-exclusion factor is exactly its signed
    sum over all eligible band subsets, with an explicit eligibility
    indicator. This is the model's actual upper-weight expansion. -/
theorem evenBandIE_eq_subset_sum (S : Finset α) (A : α→Prop) [DecidablePred A] (k : ℕ) :
    evenBandIE S A k =
      ∑ U∈boundedSieveSubsets S (2*k),if ∀ x∈U,A x then (-1:ℤ)^(U.card) else 0 := by
  classical
  rw [←Finset.sum_filter,boundedSieveSubsets_filter,boundedSieveSubsets_biUnion]
  rw [Finset.sum_biUnion ((S.filter A).pairwise_disjoint_powersetCard.set_pairwise _)]
  unfold evenBandIE
  apply Finset.sum_congr rfl
  intro j _
  have he (U : Finset α) (hU : U∈(S.filter A).powersetCard j) :
      (-1:ℤ)^U.card=(-1:ℤ)^j := by rw [(Finset.mem_powersetCard.mp hU).2]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_comm]

#print axioms evenBandIE_eq_subset_sum
end
end Pratt
