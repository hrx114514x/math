import Suite.MatroidV10OneThirdParallelSlot
import Suite.MatroidV10SlotInterpretation

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype B]

theorem filter_part_insert (part : E → B) (e : E) (b : B) (S : Finset E) :
    (insert e S).filter (fun v => part v=b) =
      if part e=b then insert e (S.filter (fun v => part v=b)) else S.filter (fun v => part v=b) := by
  classical
  by_cases h : part e=b
  · rw [if_pos h]
    ext z
    by_cases hz : z=e
    · subst z
      simp [h]
    · simp [hz]
  · rw [if_neg h]
    ext z
    by_cases hz : z=e
    · subst z
      simp [h]
    · simp [hz]

/-- Distinct summands contribute independent insertion increments. -/
theorem distinct_summand_insert_modular
    (part : E → B) (r : B → Finset E → ℕ)
    (R : Finset E → ℕ) (hd : ∀ A, R A = ∑ b : B, r b (A.filter (fun x => part x = b)))
    (S : Finset E) (e f : E) (h : part e ≠ part f) :
    R (insert e (insert f S)) + R S = R (insert e S) + R (insert f S) := by
  classical
  simp only [hd,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [filter_part_insert]
  by_cases hb : part e=b
  · have hf : part f ≠ b := fun h' => h (hb.trans h'.symm)
    simp [hb,hf]
  · simp [hb,add_comm]

/-- A projected outside parallel slot is contained in one original
    direct-sum summand. This is actual quotient equality, not a declared
    coloring convention. -/
theorem contracted_slot_respects_original_summand
    (part : E → B) (r : B → Finset E → ℕ)
    (R : Finset E → ℕ) (hd : ∀ A, R A = ∑ b : B, r b (A.filter (fun x => part x = b)))
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → R X ≤ R Y)
    (hs : ∀ X Y, R (X ∪ Y) + R (X ∩ Y) ≤ R X + R Y)
    (S : Finset E) (e f : {e : E // R (insert e S)=R S+1})
    (h : Quotient.mk (contractedParallel R S hm hs) e =
      Quotient.mk (contractedParallel R S hm hs) f) : part e.val=part f.val := by
  have hRank := (contracted_slots_eq_iff R S hm hs e f).1 h
  by_contra! hne
  have hSum := distinct_summand_insert_modular part r R hd S e.val f.val hne
  rw [e.property,f.property] at hSum
  omega

/-- Original parallel nonloops cannot come from distinct summands. -/
theorem parallel_respects_original_summand
    (part : E → B) (r : B → Finset E → ℕ)
    (R : Finset E → ℕ) (hd : ∀ A, R A = ∑ b : B, r b (A.filter (fun x => part x = b)))
    (h0 : R ∅=0) (e f : E) (he : R {e}=1) (hf : R {f}=1) (hPair : R {e,f}≤1) :
    part e=part f := by
  by_contra! hne
  have h := distinct_summand_insert_modular part r R hd ∅ e f hne
  change R {e,f}+R ∅=R {e}+R {f} at h
  rw [h0,he,hf] at h
  omega

/-- A genuine projected slot touching a simple label lies in its rank-one
    summand. Its total original mass is therefore at most one. -/
theorem projected_slot_containing_simple_is_not_overloaded
    (part : E → B) (r : B → Finset E → ℕ)
    (R : Finset E → ℕ) (hd : ∀ A, R A = ∑ b : B, r b (A.filter (fun x => part x = b)))
    (h0 : R ∅=0) (hLocalZero : ∀ b, r b ∅=0) (hSingle : ∀ e, R {e}=1)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → R X ≤ R Y)
    (hs : ∀ X Y, R (X ∪ Y) + R (X ∩ Y) ≤ R X + R Y)
    (x : E → ℝ) (hx : ∀ A, rankLoad x A ≤ R A) (S W : Finset E)
    (e : E) (he : e∈W) (hSimple : ∀ A : Finset E, (∀ f∈A, part f=part e) → r (part e) A ≤ 1)
    (L : Sum E (Quotient (contractedParallel R S hm hs)))
    (hCenter : ∀ f, L=Sum.inl f → ∀ g∈W, R {g,f}≤1)
    (hOutside : ∀ a, L=Sum.inr a → ∀ g∈W, ∃ h,
      Quotient.mk (contractedParallel R S hm hs) (⟨g,h⟩ : {v : E // R (insert v S)=R S+1})=a) :
    rankLoad x W ≤ 1 := by
  have hSame (g : E) (hg : g∈W) : part g=part e := by
    cases L with
    | inl f =>
      exact (parallel_respects_original_summand part r R hd h0 g f (hSingle g) (hSingle f)
        (hCenter f rfl g hg)).trans
        (parallel_respects_original_summand part r R hd h0 e f (hSingle e) (hSingle f)
          (hCenter f rfl e he)).symm
    | inr a =>
      obtain ⟨he',hL⟩ := hOutside a rfl e he
      obtain ⟨hg',hG⟩ := hOutside a rfl g hg
      exact contracted_slot_respects_original_summand part r R hd hm hs S ⟨g,hg'⟩ ⟨e,he'⟩ (hG.trans hL.symm)
  have hR : R W≤1 := by
    rw [direct_sum_same_part_rank part r R hd hLocalZero W (part e) hSame]
    exact hSimple W hSame
  exact (hx W).trans (by exact_mod_cast hR)

#print axioms projected_slot_containing_simple_is_not_overloaded
#print axioms parallel_respects_original_summand
#print axioms distinct_summand_insert_modular
#print axioms contracted_slot_respects_original_summand
end
end MatroidBounds
