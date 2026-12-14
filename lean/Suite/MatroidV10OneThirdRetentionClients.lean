import Suite.MatroidV10OneThirdClients
import Suite.MatroidV10OneThirdRetention

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype C]

/-- Single-blocker actual retention rule. The designated client carries
    exactly its actual blockers, not only a price inequality. -/
theorem half_price_single_client
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (S : Finset E) (e f : E) (i : C) (he : e ∉ S) (hf : f ∈ S)
    (hPar : realParallel (r i) f e)
    (hFree : ∀ c, c ≠ i → r c (insert e S) ≠ r c S)
    (hGain : q f/2 < q e) :
    ∃ u : HalfPriceClient r q S f, u.item=e := by
  classical
  let piv (c : C) := if c=i then some f else none
  refine ⟨⟨e,he,piv,∅,Finset.empty_subset _,?_,?_,?_,?_⟩,rfl⟩
  · simpa [rankLoad] using hGain
  · intro c p h
    by_cases hc : c=i
    · subst c
      have hp : f=p := by simpa [piv] using h
      subst p
      exact ⟨hf,Finset.mem_insert_self _ _,hPar⟩
    · simp [piv,hc] at h
  · intro c h
    have hc : c≠i := fun h' => by simp [piv,h'] at h
    have hn := hFree c hc
    have hm := hr.mono c (Finset.subset_insert e S)
    have h1 := hr.step c S e
    omega
  · exact ⟨i,by simp [piv]⟩

/-- Two genuine blockers at half price give a retained client with one
    auxiliary pivot, independently of which half-price pivot is chosen. -/
theorem half_price_double_client
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (S : Finset E) (hS : commonRankIndependent r S)
    (e f g : E) (i j : C) (hij : i ≠ j) (he : e ∉ S) (hqe : 0 < q e)
    (hf : f ∈ S) (hg : g ∈ S)
    (hPar₁ : realParallel (r i) f e) (hPar₂ : realParallel (r j) g e)
    (hFree : ∀ c, c ≠ i → c ≠ j → r c (insert e S) ≠ r c S)
    (hPrice₁ : q f ≤ q e/2) (hPrice₂ : q g ≤ q e/2)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S) :
    ∃ u : HalfPriceClient r q S f, u.item=e := by
  classical
  have hfree (c : C) (hci : c≠i) (hcj : c≠j) : r c (insert e S) = r c S+1 := by
    have hn := hFree c hci hcj
    have hm := hr.mono c (Finset.subset_insert e S)
    have h1 := hr.step c S e
    omega
  obtain ⟨hne,hPf,hPg⟩ := one_third_two_blocker_halfprice r hr S hS q e f g he hqe hf hg hPrice₁ hPrice₂ hopt (by
    intro c
    by_cases hci : c=i
    · subst c
      exact Or.inr (Or.inl hPar₁)
    by_cases hcj : c=j
    · subst c
      exact Or.inr (Or.inr hPar₂)
    exact Or.inl (hfree c hci hcj))
  let piv (c : C) := if c=i then some f else if c=j then some g else none
  refine ⟨⟨e,he,piv,{g},Finset.singleton_subset_iff.mpr hg,?_,?_,?_,?_⟩,rfl⟩
  · simp only [rankLoad,Finset.sum_singleton]
    linarith only [hqe,hPf,hPg]
  · intro c p h
    by_cases hc : c=i
    · subst c
      have hp : f=p := by simpa [piv] using h
      subst p
      exact ⟨hf,Finset.mem_insert_self _ _,hPar₁⟩
    by_cases hc' : c=j
    · subst c
      have hp : g=p := by simpa [piv,Ne.symm hij] using h
      subst p
      exact ⟨hg,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),hPar₂⟩
    · simp [piv,hc,hc'] at h
  · intro c h
    have hc : c≠i := fun h' => by simp [piv,h'] at h
    have hc' : c≠j := fun h' => by simp [piv,h',Ne.symm hij] at h
    exact hfree c hc hc'
  · exact ⟨i,by simp [piv]⟩

#print axioms half_price_single_client
#print axioms half_price_double_client
end
end MatroidBounds
