import Suite.PrattIterates

namespace Pratt
open scoped BigOperators

/-- Walk backwards in an occurrence process, allowing equality for persistence. -/
theorem queue_backtrace {α : Type*} (A : ℕ → α → Prop) (child : α → α → Prop)
    (hstep : ∀ k p, A (k+1) p → A k p ∨ ∃ r, A k r ∧ child p r)
    (k : ℕ) (p : α) (hp : A k p) :
    ∃ f : ℕ → α, f k = p ∧ (∀ i ≤ k, A i (f i)) ∧
      (∀ i < k, f (i+1) = f i ∨ child (f (i+1)) (f i)) := by
  induction k generalizing p with
  | zero =>
      exact ⟨fun _ => p,rfl,fun i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ hp,
        fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ j ih =>
      have hP : ∃ r, A j r ∧ (p = r ∨ child p r) := by
        rcases hstep j p hp with h | ⟨r,hr,hc⟩
        · exact ⟨p,h,Or.inl rfl⟩
        · exact ⟨r,hr,Or.inr hc⟩
      obtain ⟨r,hr,hpr⟩ := hP
      obtain ⟨f,hf,hA,hC⟩ := ih r hr
      let g (i : ℕ) := if i=j+1 then p else f i
      refine ⟨g,by simp [g],fun i hi => ?_,fun i hi => ?_⟩
      · by_cases H : i=j+1
        · subst i; simpa [g] using hp
        · simpa [g,H] using hA i (by omega)
      · by_cases H : i=j
        · subst i
          simpa [g,hf] using hpr
        · simpa [g,show i≠j+1 by omega,show i+1≠j+1 by omega,H] using hC i (by omega)

theorem queue_backtrace_rank {α : Type*} (f : ℕ → α) (rank : α → ℕ)
    (k : ℕ) (hstep : ∀ i < k, f (i+1) = f i ∨ rank (f (i+1)) < rank (f i)) :
    ∀ i j, i ≤ j → j ≤ k → f i = f j ∨ rank (f j) < rank (f i) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => Or.inl rfl
  | succ j hij ih =>
      intro hj
      rcases ih (by omega) with h | h <;> rcases hstep j (by omega) with h' | h'
      · exact Or.inl (h.trans h'.symm)
      · exact Or.inr (by rwa [h])
      · exact Or.inr (by rwa [h'])
      · exact Or.inr (h'.trans h)

theorem queue_trace_rank_bounds {α : Type*} [DecidableEq α] (f : ℕ → α)
    (rank : α → ℕ) (k : ℕ)
    (hstep : ∀ i < k, f (i+1) = f i ∨ rank (f (i+1)) < rank (f i)) :
    ((Finset.range (k+1)).image f).card ≤ rank (f 0)+1 := by
  classical
  let s := (Finset.range (k+1)).image f
  have strong := queue_backtrace_rank f rank k hstep
  have inj : Set.InjOn rank (↑s : Set α) := by
    intro x hx y hy hEq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show x ∈ s from hx)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (show y ∈ s from hy)
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases le_total i j with h | h
    · rcases strong i j h (by omega) with He | Hl
      · exact He
      · omega
    · rcases strong j i h (by omega) with He | Hl
      · exact He.symm
      · omega
  have sub : s.image rank ⊆ Finset.range (rank (f 0)+1) := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have H := Finset.mem_range.mp hi
    rw [Finset.mem_range]
    rcases strong 0 i (Nat.zero_le _) (by omega) with He | Hl
    · rw [← He]; omega
    · omega
  have H := Finset.card_le_card sub
  rwa [Finset.card_image_of_injOn inj,Finset.card_range] at H

/-- A survivor has a long-lived label on some actual backtrace.
    The lifetime counts active times; it is not an external budget certificate. -/
theorem queue_has_long_ancestor {α : Type*} [DecidableEq α]
    (A : ℕ → α → Prop) [∀ k p, Decidable (A k p)]
    (child : α → α → Prop) (rank : α → ℕ)
    (hstep : ∀ k p, A (k+1) p → A k p ∨ ∃ r, A k r ∧ child p r)
    (hrank : ∀ p r, child p r → rank p < rank r)
    (h : ℕ) (hinit : ∀ p, A 0 p → rank p + 1 ≤ h)
    (k : ℕ) (p : α) (hp : A k p) :
    ∃ f : ℕ → α, f k=p ∧ (∀ i ≤ k, A i (f i)) ∧
      (∀ i < k, f (i+1)=f i ∨ child (f (i+1)) (f i)) ∧
      ∃ j ≤ k, k+1 ≤ h*((Finset.range (k+1)).filter (fun i => A i (f j))).card := by
  classical
  obtain ⟨f,hf,hA,hC⟩ := queue_backtrace A child hstep k p hp
  let s := (Finset.range (k+1)).image f
  let w (a : α) := ((Finset.range (k+1)).filter (fun i => A i a)).card
  have hne : s.Nonempty := ⟨f 0,Finset.mem_image.mpr ⟨0,by simp,rfl⟩⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s w hne
  have hCount : (k+1) ≤ ∑ a ∈ s, w a := by
    calc
      (k+1) = (Finset.range (k+1)).card := by simp
      _ = ∑ a ∈ s, ((Finset.range (k+1)).filter (fun i => f i=a)).card :=
        by
          rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_eq_self.mpr]
          exact fun i hi => Finset.mem_image_of_mem _ hi
      _ ≤ ∑ a ∈ s,w a := by
        apply Finset.sum_le_sum
        intro b _
        apply Finset.card_le_card
        intro i hi
        obtain ⟨hr,he⟩ := Finset.mem_filter.mp hi
        apply Finset.mem_filter.mpr
        exact ⟨hr, he ▸ (hA i (by have H := Finset.mem_range.mp hr;omega))⟩
  have hs : s.card ≤ h :=
    (queue_trace_rank_bounds f rank k (fun i hi => (hC i hi).imp id (fun H => hrank _ _ H))).trans
      (hinit _ (hA 0 (Nat.zero_le _)))
  have hsum : (∑ b ∈ s,w b) ≤ h*w a := by
    calc
      _ ≤ ∑ _b ∈ s,w a := Finset.sum_le_sum hmax
      _ = s.card*w a := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨f,hf,hA,hC,j,by have H := Finset.mem_range.mp hj;omega,hCount.trans hsum⟩

#print axioms queue_has_long_ancestor
end Pratt
