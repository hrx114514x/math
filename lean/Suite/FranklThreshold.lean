import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace FranklThreshold
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def admissible (m u : V → ℕ) := ∀ i, 1 ≤ u i ∧ u i ≤ m i

def answers (Q : Finset (V → ℕ)) (u : V → ℕ) : Finset (V → ℕ) :=
  Q.filter (fun e => u ≤ e)

/-- The meet of a subcollection after adjoining the top grid point. -/
def meet (m : V → ℕ) (S : Finset (V → ℕ)) : V → ℕ :=
  fun i => (insert m S).inf' (⟨m, mem_insert_self m S⟩) (fun e => e i)

theorem le_meet_iff {m u : V → ℕ} {S : Finset (V → ℕ)} :
    u ≤ meet m S ↔ u ≤ m ∧ ∀ e ∈ S, u ≤ e := by
  constructor
  · intro h
    exact ⟨fun i => (h i).trans (Finset.inf'_le _ (mem_insert_self ..)),
      fun e he i => (h i).trans (Finset.inf'_le _ (mem_insert_of_mem he))⟩
  · rintro ⟨hm, hS⟩ i
    apply (Finset.le_inf'_iff _ _).mpr
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact hm i
    · exact hS e he i

theorem meet_mem_grid {m : V → ℕ} (hm : ∀ i, 1 ≤ m i)
    {Q S : Finset (V → ℕ)} (hQ : ∀ e ∈ Q, admissible m e) (hS : S ⊆ Q) :
    admissible m (meet m S) := by
  intro i
  refine ⟨(le_meet_iff.mpr ⟨hm, fun e he j => (hQ e (hS he) j).1⟩) i, ?_⟩
  exact Finset.inf'_le _ (mem_insert_self ..)

theorem answers_meet {m u : V → ℕ} (h : admissible m u) (Q : Finset (V → ℕ)) :
    answers Q (meet m (answers Q u)) = answers Q u := by
  have hle : u ≤ meet m (answers Q u) :=
    le_meet_iff.mpr ⟨fun i => (h i).2, fun _ he => (mem_filter.mp he).2⟩
  ext e
  simp only [answers, mem_filter]
  refine ⟨fun he => ⟨he.1, hle.trans he.2⟩, fun he => ⟨he.1, ?_⟩⟩
  intro i
  exact Finset.inf'_le _ (mem_insert_of_mem (mem_filter.mpr he))

theorem meet_answers_meet (m : V → ℕ) {Q S : Finset (V → ℕ)} (hS : S ⊆ Q) :
    meet m (answers Q (meet m S)) = meet m S := by
  apply le_antisymm
  · apply le_meet_iff.mpr
    refine ⟨fun i => Finset.inf'_le _ (mem_insert_self ..), fun e he i => ?_⟩
    exact Finset.inf'_le _ (mem_insert_of_mem
      (mem_filter.mpr ⟨hS he, fun j => Finset.inf'_le _ (mem_insert_of_mem he)⟩))
  · exact le_meet_iff.mpr ⟨fun i => Finset.inf'_le _ (mem_insert_self ..),
      fun _ he => (mem_filter.mp he).2⟩

/-- Theorem 1's exact counting equivalence, for arbitrary dimensions and query sets.
Using u = v+1 changes the strict comparisons v_i < e_i to u_i ≤ e_i. -/
noncomputable def answerEquivMeets (m : V → ℕ) (Q : Finset (V → ℕ))
    (hm : ∀ i, 1 ≤ m i) (hQ : ∀ e ∈ Q, admissible m e) :
    {A : Finset (V → ℕ) // ∃ u, admissible m u ∧ answers Q u = A} ≃
    {v : V → ℕ // ∃ S ⊆ Q, meet m S = v} where
  toFun A := ⟨meet m A.1, A.2.elim fun u hu =>
    ⟨A.1, fun e he => (mem_filter.mp (hu.2.symm ▸ he)).1, rfl⟩⟩
  invFun v := ⟨answers Q v.1, v.2.elim fun S ⟨hS, hv⟩ =>
    ⟨v.1, hv ▸ meet_mem_grid hm hQ hS, rfl⟩⟩
  left_inv := by
    intro ⟨A, hA⟩
    obtain ⟨u, hu, he⟩ := hA
    subst A
    apply Subtype.ext
    exact answers_meet hu Q
  right_inv := by
    intro ⟨v, hv⟩
    obtain ⟨S, hS, he⟩ := hv
    subst v
    apply Subtype.ext
    exact meet_answers_meet m hS

/-- If a non-top meet has threshold k in coordinate i, an original query
realizes the same threshold and dominates it in every other coordinate. -/
theorem meet_threshold_dominated (m : V → ℕ) {Q S : Finset (V → ℕ)} (hS : S ⊆ Q)
    {i : V} (hi : meet m S i < m i) :
    ∃ e ∈ Q, e i = meet m S i ∧ meet m S ≤ e := by
  have h : (insert m S).inf' (⟨m, mem_insert_self m S⟩) (fun e => e i) ≤ meet m S i := le_rfl
  obtain ⟨e, he, hei⟩ := (Finset.inf'_le_iff _).mp h
  have hle : meet m S ≤ e := fun j => Finset.inf'_le _ he
  rcases mem_insert.mp he with rfl | he
  · exact (not_le_of_gt hi hei).elim
  · exact ⟨e, hS he, le_antisymm hei (hle i), hle⟩

/-- Uniform pass rate in the coordinates other than i. -/
def visibility (m : V → ℕ) (i : V) (e : V → ℕ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (e j : ℝ) / (m j : ℝ)

theorem visibility_mono (m : V → ℕ) (i : V) {e f : V → ℕ} (h : e ≤ f) :
    visibility m i e ≤ visibility m i f := by
  unfold visibility
  apply Finset.prod_le_prod
  · intro j hj
    positivity
  · intro j hj
    exact div_le_div_of_nonneg_right (by exact_mod_cast h j) (by positivity)

theorem meet_one (m e : V → ℕ) (he : e ≤ m) : meet m {e} = e := by
  apply le_antisymm
  · intro i
    exact Finset.inf'_le _ (mem_insert_of_mem (mem_singleton_self e))
  · exact le_meet_iff.mpr ⟨he, fun a ha => (mem_singleton.mp ha).symm ▸ le_rfl⟩

/-- For every proper threshold k, upper bounds on visibility are unchanged by
adjoining all the meets. Hence maximization at that threshold yields the same result. -/
theorem visibility_caps_unchanged (m : V → ℕ) (Q : Finset (V → ℕ))
    (hQ : ∀ e ∈ Q, admissible m e) (i : V) (k : ℕ) (hk : k < m i) (b : ℝ) :
    (∀ e ∈ Q, e i = k → visibility m i e ≤ b) ↔
      (∀ S ⊆ Q, meet m S i = k → visibility m i (meet m S) ≤ b) := by
  constructor
  · intro h S hS he
    obtain ⟨e, heQ, hei, hle⟩ := meet_threshold_dominated m hS (he.symm ▸ hk)
    exact (visibility_mono m i hle).trans (h e heQ (hei.trans he))
  · intro h e he hei
    have hh : meet m {e} = e := meet_one m e fun j => (hQ e he j).2
    simpa only [hh] using h {e} (singleton_subset_iff.mpr he) (by rwa [hh])

end
end FranklThreshold

#print axioms FranklThreshold.answerEquivMeets
#print axioms FranklThreshold.meet_threshold_dominated

#print axioms FranklThreshold.visibility_caps_unchanged
