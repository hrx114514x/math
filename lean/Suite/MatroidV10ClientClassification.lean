import Suite.MatroidV10ActualGroup
import Suite.MatroidV10SimplePivot
import Suite.MatroidV10MinimalCritical

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E B C : Type} [DecidableEq E] [DecidableEq B] [Fintype B]

theorem direct_sum_same_part_rank (part : E → B) (r : B → Finset E → ℕ)
    (R : Finset E → ℕ) (hd : ∀ A, R A = ∑ b : B, r b (A.filter (fun x => part x = b)))
    (hzero : ∀ b, r b ∅ = 0) (F : Finset E) (b : B)
    (hF : ∀ e ∈ F, part e = b) : R F = r b F := by
  classical
  rw [hd,Finset.sum_eq_single b]
  · rw [Finset.filter_eq_self.mpr hF]
  · intro c _ hc
    have he : F.filter (fun x => part x = c) = ∅ := by
      ext e
      simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false,not_and]
      intro h₁ h₂
      exact hc (h₂.symm.trans (hF e h₁))
    rw [he,hzero]
  · simp

/-- Every singly blocked exterior element outside the exceptional closure
    is an actual simple client, with original rank-one parallel pivot.
    Positive maximal prices make it no dearer than its selected pivot. -/
theorem classify_singly_blocked_client
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (i : C) (e : E) (S I : Finset E)
    (part : E → B) (localRank : B → Finset E → ℕ)
    (hd : ∀ A, r i A = ∑ b : B, localRank b (A.filter (fun x => part x = b)))
    (h0 : ∀ b, localRank b ∅ = 0) (hcard : ∀ b F, localRank b F ≤ F.card)
    (hsimple : ∀ f ∉ I, ∀ F : Finset E,
      (∀ a ∈ F, part a = part f) → localRank (part f) F ≤ 1)
    (hS : commonRankIndependent r S) (he : e ∉ S)
    (hBlock : r i (insert e S) = r i S)
    (hClear : r i (insert e (S ∩ I)) ≠ r i (S ∩ I))
    (hFree : ∀ c, c ≠ i → r c (insert e S) ≠ r c S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S) :
    ∃ f, f ∈ S ∧ f ∉ I ∧ q e ≤ q f ∧
      ∃ u : SimpleClient r S f, u.item = e ∧ u.blocker = i := by
  classical
  obtain ⟨f,hf,_⟩ := direct_sum_blocker_outside_exceptional_closure part localRank (r i) hd
    hcard e S (S ∩ I) I rfl (fun f _ h => hsimple f h) (hS i) hBlock hClear
  obtain ⟨hfS,hfJ,hp,hf1,hp1⟩ := hf
  have hfI : f ∉ I := fun hh => hfJ (Finset.mem_inter.mpr ⟨hfS,hh⟩)
  have hp' : r i {f,e} ≤ 1 := by
    rw [Finset.pair_comm]
    rw [direct_sum_same_part_rank part localRank (r i) hd h0 _ (part e)]
    · exact hp1.le
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rfl
      · exact hp
  have hfree (c : C) (hc : c ≠ i) : r c (insert e S) = r c S + 1 := by
    have hmono := hr.mono c (Finset.subset_insert e S)
    have hstep := hr.step c S e
    have hh := hFree c hc
    omega
  have hq : q e ≤ q f := by
    apply le_of_not_gt
    intro h
    obtain ⟨c,hc,hc'⟩ := cheaper_parallel_pivot_forces_another_blocker r q
      hr.mono hr.submod hr.cardLe hr.step S f e i hfS he hS
      ⟨hr.singleton i f,hr.singleton i e,hp'⟩ h hopt
    rw [hfree c hc,hS c] at hc'
    exact lt_irrefl _ hc'
  exact ⟨f,hfS,hfI,hq,⟨⟨e,i,he,⟨hr.singleton i f,hr.singleton i e,hp'⟩,hfree⟩,rfl,rfl⟩⟩

#print axioms classify_singly_blocked_client
end
end MatroidBounds
