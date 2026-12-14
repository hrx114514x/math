import Suite.MatroidV10OneThirdRuleExtraction

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C] [Nonempty C]

/-- The three deterministic Part II retention rules make one common
    pivot assignment and produce a genuine cheap reverse witness for
    every singly blocked unretained eligible element. -/
theorem select_half_price_groups
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (hq : ∀ e, 0 < q e) (S P : Finset E)
    (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S) :
    ∃ kept : E → Option E,
      (∀ e ∈ S ∩ P, kept e=some e) ∧
      (∀ e ∈ S, e∉P → kept e=none) ∧
      (∀ e f, kept e=some f → f∈S∩P ∧
        (e=f ∨ ∃ v : HalfPriceClient r q S f, v.item=e)) ∧
      (∀ e, e∉S → kept e=none → (blockerColors r S e).card=1 →
        (goodBlockingColors r P S e).Nonempty →
        ∃ f∈S∩P, q e≤q f/2 ∧ ∃ c, realParallel (r c) f e) ∧
      (∀ e, e∉S → (blockerColors r S e).card=2 →
        (goodBlockingColors r P S e).card=2 →
        (simpleHalfNeighbors r q P S e).card=2 → kept e ≠ none) := by
  classical
  have hLocal (e : E) : ∃ v : Option E,
      (e ∈ S ∩ P → v=some e) ∧
      (e ∈ S → e∉P → v=none) ∧
      (∀ f, v=some f → f∈S∩P ∧
        (e=f ∨ ∃ w : HalfPriceClient r q S f, w.item=e)) ∧
      (e∉S → v=none → (blockerColors r S e).card=1 →
        (goodBlockingColors r P S e).Nonempty →
        ∃ f∈S∩P, q e≤q f/2 ∧ ∃ c, realParallel (r c) f e) ∧
      (e∉S → (blockerColors r S e).card=2 →
        (goodBlockingColors r P S e).card=2 →
        (simpleHalfNeighbors r q P S e).card=2 → v ≠ none) := by
    by_cases heS : e∈S
    · by_cases heP : e∈P
      · refine ⟨some e,fun _ => rfl,fun _ h => (h heP).elim,?_,fun h => (h heS).elim,
          fun h => (h heS).elim⟩
        intro f h
        cases Option.some.inj h
        exact ⟨Finset.mem_inter.mpr ⟨heS,heP⟩,Or.inl rfl⟩
      · exact ⟨none,fun h => (heP (Finset.mem_inter.mp h).2).elim,fun _ _ => rfl,
          by simp,fun h => (h heS).elim,fun h => (h heS).elim⟩
    have hF₁ : e ∈ S ∩ P → False := fun h => heS (Finset.mem_inter.mp h).1
    by_cases hSingle : (blockerColors r S e).card=1 ∧ (goodBlockingColors r P S e).Nonempty
    · obtain ⟨i,hi⟩ := hSingle.2
      obtain ⟨f,hf,hPar⟩ := (Finset.mem_filter.mp hi).2
      have hBlocked : i ∈ blockerColors r S e := goodBlockingColors_subset r hr P S e hi
      have hW : ({i} : Finset C) = blockerColors r S e := Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr hBlocked) (by simp [hSingle.1])
      have hFree (c : C) (hc : c≠i) : r c (insert e S) ≠ r c S := by
        intro hh
        have h : c ∈ blockerColors r S e := Finset.mem_filter.mpr ⟨Finset.mem_univ c,hh⟩
        change c ∈ blockerColors r S e at h
        rw [← hW] at h
        exact hc (Finset.mem_singleton.mp h)
      by_cases hPrice : q f/2 < q e
      · obtain ⟨u,hu⟩ := half_price_single_client r hr q S e f i heS (Finset.mem_inter.mp hf).1 hPar hFree hPrice
        refine ⟨some f,fun h => (hF₁ h).elim,fun h => (heS h).elim,?_,by simp,by simp⟩
        intro g h
        cases Option.some.inj h
        exact ⟨hf,Or.inr ⟨u,hu⟩⟩
      · exact ⟨none,fun h => (hF₁ h).elim,fun _ _ => rfl,by simp,fun _ _ _ _ =>
          ⟨f,hf,le_of_not_gt hPrice,i,hPar⟩,
          fun _ hb _ _ => (by rw [hSingle.1] at hb; norm_num at hb)⟩
    by_cases hDouble : (blockerColors r S e).card=2 ∧ (goodBlockingColors r P S e).card=2 ∧
        (simpleHalfNeighbors r q P S e).card=2
    · obtain ⟨f,hf,u,hu⟩ := forced_double_retention_client r hr q P S hS e heS (hq e) hopt
        hDouble.1 hDouble.2.1 hDouble.2.2
      refine ⟨some f,fun h => (hF₁ h).elim,fun h => (heS h).elim,?_,by simp,by simp⟩
      intro g h
      cases Option.some.inj h
      exact ⟨hf,Or.inr ⟨u,hu⟩⟩
    exact ⟨none,fun h => (hF₁ h).elim,fun _ _ => rfl,by simp,
      fun _ _ hb ha => (hSingle ⟨hb,ha⟩).elim,
      fun _ hb ha hc => (hDouble ⟨hb,ha,hc⟩).elim⟩
  choose kept hk using hLocal
  exact ⟨kept,fun e he => (hk e).1 he,fun e he h => (hk e).2.1 he h,
    fun e f h => (hk e).2.2.1 f h,fun e h₁ h₂ h₃ h₄ => (hk e).2.2.2.1 h₁ h₂ h₃ h₄,
    fun e h₁ h₂ h₃ h₄ => (hk e).2.2.2.2 h₁ h₂ h₃ h₄⟩

#print axioms select_half_price_groups
end
end MatroidBounds
