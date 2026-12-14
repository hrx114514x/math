import Suite.FranklV22YZExteriorActualUniqueOmittingPool

namespace FranklV22YZExteriorS10Capture
open FranklV22YZExteriorActualUniqueOmittingPool
open FranklV22YZExteriorActualMarkedSingleReturn
open Finset
open scoped BigOperators
open Classical
variable {A : Type*}

def poolOmitted (om : A→Bool) (z : Fin 3→A×A) (s : Fin 3→Fin 2) : Prop :=
  ∀ j,om (oriented (z j) (s j))=true

def allPoolsOmitted (om : A→Bool) (z : Fin 3→A×A) : Prop :=
  ∀ s,poolOmitted om z s

noncomputable def singledOmittingPool (eps U : ℝ) (x : A→ℝ) (om : A→Bool) (z : Fin 3→A×A) : Prop :=
  ∃ s,poolOmitted om z s ∧ (∀ t,poolOmitted om z t→t=s) ∧
    s 0=selectedHighSide eps U x (z 0)

theorem all_pools_omit_iff (om : A→Bool) (z : Fin 3→A×A) :
    allPoolsOmitted om z ↔ ∀ j,om (z j).1=true ∧ om (z j).2=true := by
  constructor
  · intro h j
    have Z := h (fun _=>0) j
    have O := h (fun _=>1) j
    exact ⟨by simpa [oriented] using Z,by simpa [oriented] using O⟩
  · intro h s j
    by_cases H : s j=0
    · simpa [oriented,H] using (h j).1
    · simpa [oriented,H] using (h j).2

/-- On a union-present all-three marked cut, the event used for the
increment is exactly the unique omitting orientation using the
distinguished high-rate arm. -/
theorem actual_s10_singled_event_iff (eps U : ℝ) (x : A→ℝ) (om : A→Bool) (z : Fin 3→A×A)
    (M : ∀ j,marked eps U x (z j))
    (present : ∀ j,¬(om (z j).1=true ∧ om (z j).2=true)) :
    singledOmittingPool eps U x om z ↔
      ∀ j,if j=0 then highSole eps U x om (z j) else markedSplit eps U x om (z j) := by
  constructor
  · rintro ⟨s,O,_,H⟩
    have split (j : Fin 3) : om (z j).1≠om (z j).2 := by
      have P := O j
      by_cases S : s j=0
      · have T : om (z j).1=true := by simpa [oriented,S] using P
        intro Q
        exact present j ⟨T,Q.symm.trans T⟩
      · have T : om (z j).2=true := by simpa [oriented,S] using P
        intro Q
        exact present j ⟨Q.trans T,T⟩
    have L : ∀ j,markedSplit eps U x om (z j) := fun j=>⟨M j,split j⟩
    intro j
    by_cases J : j=0
    · subst j
      rw [if_pos rfl]
      apply (unique_pool_selects_high_iff eps U x om _ (L 0)).mp
      exact ((split_pick_iff om (z 0) (s 0) (split 0)).mp (O 0)).symm.trans H
    · simp [J,L j]
  · intro E
    have L : ∀ j,markedSplit eps U x om (z j) := by
      intro j
      by_cases J : j=0
      · exact highSole_subset_split eps U x om _ (by simpa [J] using E j)
      · simpa [J] using E j
    let s : Fin 3→Fin 2 := fun j=>omitSide om (z j)
    refine ⟨s,?_,?_,?_⟩
    · intro j
      exact (split_pick_iff om (z j) (s j) (L j).2).mpr rfl
    · intro t B
      funext j
      exact (split_pick_iff om (z j) (t j) (L j).2).mp (B j)
    · apply (unique_pool_selects_high_iff eps U x om _ (L 0)).mpr
      simpa using E 0

theorem s10_no_overlap (eps U : ℝ) (x : A→ℝ) (om : A→Bool) (z : Fin 3→A×A) :
    allPoolsOmitted om z → ¬singledOmittingPool eps U x om z := by
  rintro All ⟨s,_,unique,_⟩
  have E := congrFun ((unique (fun _=>0) (All _)).trans (unique (fun _=>1) (All _)).symm) (0:Fin 3)
  exact (by decide : (0:Fin 2)≠1) E

end FranklV22YZExteriorS10Capture
#print axioms FranklV22YZExteriorS10Capture.actual_s10_singled_event_iff
#print axioms FranklV22YZExteriorS10Capture.s10_no_overlap

