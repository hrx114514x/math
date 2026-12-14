import Suite.MatroidV10ParallelDistinct

namespace MatroidBounds
open scoped BigOperators
noncomputable section
variable {E C : Type} [Fintype E] [Fintype C] [Nonempty C] [DecidableEq E]
set_option maxHeartbeats 0

/-- Distinct selected cheaper parallel elements inject into the set of
    actual blocking colors of their common expensive outside endpoint. -/
theorem reverse_parallel_multiplicity_bound
    (r : C → Finset E → ℕ) (q : E → ℝ)
    (hm : ∀ c, ∀ ⦃A B⦄, A ⊆ B → r c A ≤ r c B)
    (hs : ∀ c A B, r c (A ∪ B) + r c (A ∩ B) ≤ r c A + r c B)
    (hcard : ∀ c X, r c X ≤ X.card)
    (hstep : ∀ c X e, r c (insert e X) ≤ r c X + 1)
    (S : Finset E) (f : E)
    (hS : ∀ c, r c S = S.card)
    (hopt : ∀ T : Finset E, (∀ c, r c T = T.card) → rankLoad q T ≤ rankLoad q S) :
    let T := S.filter (fun e => q e < q f ∧ ∃ c : C, r c {f} = 1 ∧
      r c {e} = 1 ∧ r c {f,e} ≤ 1)
    let W := Finset.univ.filter (fun c : C => r c (insert f S) = r c S)
    T.card ≤ W.card ∧ (T.Nonempty → f ∉ S ∧ 2 ≤ W.card) := by
  classical
  dsimp only
  let W := Finset.univ.filter (fun c : C => r c (insert f S) = r c S)
  let T := S.filter (fun e => q e < q f ∧ ∃ c : C, r c {f} = 1 ∧
      r c {e} = 1 ∧ r c {f,e} ≤ 1)
  have hS' (e : E) (he : e ∈ T) : e ∈ S := (Finset.mem_filter.mp he).1
  have hP (e : E) (he : e ∈ T) : ∃ c : C, r c {f} = 1 ∧
      r c {e} = 1 ∧ r c {f,e} ≤ 1 := (Finset.mem_filter.mp he).2.2
  let chooseColor (e : E) (he : e ∈ T) : C := (hP e he).choose
  have hQ (e : E) (he : e ∈ T) : r (chooseColor e he) {f} = 1 ∧
      r (chooseColor e he) {e} = 1 ∧ r (chooseColor e he) {f,e} ≤ 1 := (hP e he).choose_spec
  have hChosen (e : E) (he : e ∈ T) : chooseColor e he ∈ W := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have h := hQ e he
    rw [parallel_insert_rank_eq _ (hm _) (hs _) f e h.1 h.2.1 h.2.2 S,
      Finset.insert_eq_of_mem (hS' e he)]
  have hInject : T.card ≤ W.card := by
    apply Finset.card_le_card_of_injOn (fun e => if h : e ∈ T then chooseColor e h else Classical.choice inferInstance)
    · intro e he
      simpa [he] using hChosen e he
    · intro e he g hg h
      simp only [Finset.mem_coe] at he hg
      simp [he,hg] at h
      have h₁ := hQ e he
      have h₂ := hQ g hg
      rw [← h] at h₂
      exact unique_selected_parallel_in_color _ (hm _) (hs _) (hcard _) (hstep _) S
        (hS _) f e g (hS' e he) (hS' g hg) h₁.1 h₁.2.1 h₁.2.2 h₂.2.2
  refine ⟨hInject,?_⟩
  rintro ⟨e,he⟩
  let i := chooseColor e he
  have hq := hQ e he
  have hprice := (Finset.mem_filter.mp he).2.1
  have hf : f ∉ S := by
    intro h
    have hh := unique_selected_parallel_in_color _ (hm i) (hs i) (hcard i) (hstep i)
      S (hS i) f e f (hS' e he) h hq.1 hq.2.1 hq.2.2 (by simpa using hq.1.le)
    exact (ne_of_lt hprice) (congrArg q hh)
  have hq' : r i {e} = 1 ∧ r i {f} = 1 ∧ r i {e,f} ≤ 1 := by
    exact ⟨hq.2.1,hq.1,by rw [Finset.pair_comm]; exact hq.2.2⟩
  obtain ⟨j,hji,hj⟩ := cheaper_parallel_pivot_forces_another_blocker r q hm hs hcard hstep
    S e f i (hS' e he) hf hS hq' hprice hopt
  have hjW : j ∈ W := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have hmon := hm j (Finset.subset_insert f S)
    rw [hS j] at hmon ⊢
    omega
  have hiW : i ∈ W := hChosen e he
  have htwo : ({j,i} : Finset C) ⊆ W := Finset.insert_subset hjW (Finset.singleton_subset_iff.mpr hiW)
  refine ⟨hf,?_⟩
  simpa [hji] using (show ({j,i} : Finset C).card ≤ W.card from Finset.card_le_card htwo)

#print axioms reverse_parallel_multiplicity_bound
end
end MatroidBounds
