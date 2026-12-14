import Suite.PrattV14SieveSupport

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Filter an actual band selection prime by prime; this is not a fresh
    choice. Applications are the retained small-prime conductor and the
    complementary large-prime count. -/
def restrictUpperSieveChoice {B : I→Finset ℕ} {K : I→ℕ}
    (P : ℕ→Prop) [DecidablePred P] (u : UpperSieveChoices B K) :
      UpperSieveChoices (fun i=>(B i).filter P) K := fun i=>
  ⟨(u i).val.filter P,(boundedSieveSubsets_mem _ _ _).mpr
    ⟨Finset.filter_subset_filter _ ((boundedSieveSubsets_mem _ _ _).mp (u i).prop).1,
      (Finset.card_filter_le _ _).trans ((boundedSieveSubsets_mem _ _ _).mp (u i).prop).2⟩⟩

theorem restrictUpperSieveChoice_union {B : I→Finset ℕ} {K : I→ℕ}
    (P : ℕ→Prop) [DecidablePred P] (u : UpperSieveChoices B K) :
    upperSieveUnion (restrictUpperSieveChoice P u) = (upperSieveUnion u).filter P := by
  classical
  ext p
  simp only [upperSieveUnion,bandUnion,Finset.mem_biUnion,Finset.mem_univ,true_and,
    Finset.mem_filter]
  change (∃ i, p∈(u i).val.filter P) ↔ (∃ i,p∈(u i).val) ∧ P p
  simp only [Finset.mem_filter]
  aesop

theorem upperSieveSmallPart_log_support {B : I→Finset ℕ} {K : I→ℕ}
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (L : ℕ) (hL : 1≤L) (U : I→ℝ) (hU : ∀ i,0≤U i)
    (hlogs : ∀ i p,p∈B i→Real.log p≤U i)
    (u : UpperSieveChoices B K) :
    Real.log ((∏ p∈(upperSieveUnion u).filter (fun p=>p≤L),p):ℕ) ≤
      ∑ i,(2*(K i:ℝ))*min (U i) (Real.log L) := by
  have H := upperSieveDenominator_log_support
    (B:=fun i=>(B i).filter (fun p=>p≤L))
    (fun i p hp=>hP i p (Finset.mem_filter.mp hp).1)
    (fun i j hij=>(hB i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (fun i=>min (U i) (Real.log L))
    (fun i=>le_min (hU i) (Real.log_nonneg (by exact_mod_cast hL)))
    (fun i p hp=>le_min (hlogs i p (Finset.mem_filter.mp hp).1)
      (Real.log_le_log (by exact_mod_cast (hP i p (Finset.mem_filter.mp hp).1).pos)
        (by exact_mod_cast (Finset.mem_filter.mp hp).2)))
    (restrictUpperSieveChoice (fun p=>p≤L) u)
  unfold upperSieveDenominator at H
  simpa [restrictUpperSieveChoice_union] using H

theorem upperSieveLargePart_card_support {B : I→Finset ℕ} {K : I→ℕ}
    (L : ℕ) (u : UpperSieveChoices B K) :
    ((upperSieveUnion u).filter (fun p=>L<p)).card ≤
      ∑ i∈(Finset.univ : Finset I).filter (fun i=>∃ p∈B i,L<p),2*K i := by
  classical
  rw [← restrictUpperSieveChoice_union (fun p=>L<p) u]
  unfold upperSieveUnion bandUnion
  refine Finset.card_biUnion_le.trans ?_
  have H (i : I) : ((restrictUpperSieveChoice (fun p=>L<p) u i).val).card ≤
      if ∃ p∈B i,L<p then 2*K i else 0 := by
    split
    · exact ((boundedSieveSubsets_mem _ _ _).mp (restrictUpperSieveChoice (fun p=>L<p) u i).prop).2
    · rename_i hn
      have he : ((u i).val.filter (fun p=>L<p))=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro p hp
        obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
        exact hn ⟨p,((boundedSieveSubsets_mem _ _ _).mp (u i).prop).1 hp1,hp2⟩
      change ((u i).val.filter (fun p=>L<p)).card≤0
      rw [he,Finset.card_empty]
  rw [Finset.sum_filter]
  exact Finset.sum_le_sum (fun i _=>H i)

#print axioms upperSieveSmallPart_log_support
#print axioms upperSieveLargePart_card_support
end
end Pratt
