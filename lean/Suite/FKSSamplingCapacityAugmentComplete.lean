import Suite.FKSSamplingCapacityAugmentBase

namespace FKS
set_option maxHeartbeats 5800000
set_option linter.unusedSectionVars false

section
variable {E R : Type} [Fintype E] [DecidableEq E] [DecidableEq R]

def capGridIncorrect (g : E→R) (p : E→Option R) : Finset E :=
  Finset.univ.filter (fun e=>p e≠some (g e))

theorem cap_grid_take_slot_correct_count (g : E→R) (hg : Function.Injective g)
    (p : E→Option R) (e f : E) (he : p e=none) (hf : p f=some (g e)) :
    (capGridIncorrect g (capGridTakeSlot p e (g e) (some f))).card <
      (capGridIncorrect g p).card := by
  have hne : f≠e := by
    intro H
    subst f
    rw [he] at hf
    cases hf
  have hfBad : p f≠some (g f) := by
    intro H
    exact hne (hg (Option.some.inj (H.symm.trans hf)))
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro H
    have hze : z≠e := by
      intro h
      subst z
      rw [he] at H
      cases H
    have hzf : z≠f := fun h=>hfBad (h ▸ H)
    exact hz' (by simpa [capGridTakeSlot,hze,hzf,Ne.symm hzf] using H)
  · intro H
    have h : e∈capGridIncorrect g p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [he]⟩
    rw [←H] at h
    exact (Finset.mem_filter.mp h).2 (by simp [capGridTakeSlot])

/-- A full matching is used only to prove termination, not by the evaluator.
On the witnessed starting branch, each tentative swap permanently corrects
one edge and cannot displace an already correct edge. -/
theorem cap_grid_augment_walk_complete (order : List E) (cover : ∀ e,e∈order)
    (a b g : E→R) (hg : Function.Injective g) (hG : ∀ e,g e=a e∨g e=b e)
    (k : ℕ) (p : E→Option R) (e : E)
    (hP : capGridPartialEligible a b p) (hI : capGridPartialInjective p) (he : p e=none)
    (hK : (capGridIncorrect g p).card≤k) :
    ∃ q,capGridAugmentWalk order a b k p e (g e)=some q := by
  induction k generalizing p e with
  | zero =>
    have H : e∈capGridIncorrect g p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [he]⟩
    have HC := Finset.card_pos.mpr ⟨e,H⟩
    omega
  | succ k ih =>
    let o := capGridOwner order p (g e)
    let p' := capGridTakeSlot p e (g e) o
    cases h : capGridOwner order p (g e) with
    | none => exact ⟨p',by simp [capGridAugmentWalk,p',o,h]⟩
    | some f =>
      have hf := cap_grid_owner_some order p (g e) f h
      have hne : f≠e := by
        intro hFE
        subst f
        rw [he] at hf
        cases hf
      have hDiff : g f≠g e := fun H=>hne (hg H)
      have hEq := cap_grid_other_eq a b f (g e) (g f) (hP f _ hf) (hG f) hDiff
      have hPart := cap_grid_take_slot_eligible a b p e (g e) o hP (hG e)
      have hInj := cap_grid_take_slot_injective order cover p e (g e) hI
      have hF : p' f=none := by simp [p',o,h,capGridTakeSlot,hne]
      have hCount : (capGridIncorrect g p').card < (capGridIncorrect g p).card := by
        simpa only [p',o,h] using cap_grid_take_slot_correct_count g hg p e f he hf
      obtain ⟨q,H⟩ := ih p' f hPart hInj hF (by omega)
      exact ⟨q,by simpa only [capGridAugmentWalk,h,p',o,hEq] using H⟩

def capGridAugmentOne (order : List E) (a b : E→R) (fuel : ℕ)
    (p : E→Option R) (e : E) : Option (E→Option R) :=
  match p e with
  | some _ => some p
  | none =>
    match capGridAugmentWalk order a b fuel p e (a e) with
    | some q=>some q
    | none=>capGridAugmentWalk order a b fuel p e (b e)

theorem cap_grid_augment_one_correct (order : List E) (cover : ∀ e,e∈order)
    (a b : E→R) (fuel : ℕ) (p q : E→Option R) (e : E)
    (hP : capGridPartialEligible a b p) (hI : capGridPartialInjective p)
    (H : capGridAugmentOne order a b fuel p e=some q) :
    capGridPartialEligible a b q ∧ capGridPartialInjective q ∧
    ∀ f,(q f).isSome=true ↔ (p f).isSome=true∨f=e := by
  unfold capGridAugmentOne at H
  cases he : p e with
  | some r =>
    rw [he] at H
    have h := Option.some.inj H
    rw [←h]
    refine ⟨hP,hI,?_⟩
    intro f
    by_cases hf : f=e
    · simp [hf,he]
    · simp [hf]
  | none =>
    rw [he] at H
    cases h : capGridAugmentWalk order a b fuel p e (a e) with
    | some u =>
      rw [h] at H
      have h' := Option.some.inj H
      rw [←h']
      exact cap_grid_augment_walk_correct order cover a b fuel p u e _ hP hI he (Or.inl rfl) h
    | none =>
      rw [h] at H
      exact cap_grid_augment_walk_correct order cover a b fuel p q e _ hP hI he (Or.inr rfl) H

theorem cap_grid_augment_one_complete (order : List E) (cover : ∀ e,e∈order)
    (a b g : E→R) (hg : Function.Injective g) (hG : ∀ e,g e=a e∨g e=b e)
    (p : E→Option R) (e : E) (hP : capGridPartialEligible a b p) (hI : capGridPartialInjective p) :
    ∃ q,capGridAugmentOne order a b (Fintype.card E) p e=some q := by
  unfold capGridAugmentOne
  cases he : p e with
  | some r => exact ⟨p,rfl⟩
  | none =>
    obtain ⟨q,hQ⟩ := cap_grid_augment_walk_complete order cover a b g hg hG _ p e hP hI he
      (Finset.card_le_univ _)
    rcases hG e with h|h
    · rw [h] at hQ
      rw [hQ]
      exact ⟨q,rfl⟩
    · rw [h] at hQ
      cases H : capGridAugmentWalk order a b (Fintype.card E) p e (a e) with
      | none => exact ⟨q,hQ⟩
      | some t => exact ⟨t,rfl⟩

#print axioms cap_grid_augment_one_complete
end
end FKS
