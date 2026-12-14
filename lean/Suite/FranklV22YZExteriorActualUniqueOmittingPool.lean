import Suite.FranklV22YZExteriorActualMarkedSingleReturn

namespace FranklV22YZExteriorActualUniqueOmittingPool
open FranklV22YZExteriorActualMarkedSingleReturn
variable {A : Type*}

def oriented (z : A×A) (s : Fin 2) : A := if s=0 then z.1 else z.2
def omitSide (om : A→Bool) (z : A×A) : Fin 2 := if om z.1 then 0 else 1

theorem split_pick_iff (om : A→Bool) (z : A×A) (s : Fin 2)
    (split : om z.1≠om z.2) :
    om (oriented z s)=true ↔ s=omitSide om z := by
  fin_cases s <;> cases F : om z.1 <;> cases G : om z.2 <;> simp_all [oriented,omitSide]

/-- If all returns at a known union-presence bit split, there is one and
only one ordered choice of arms whose pooled bit is omitted. -/
theorem literal_single_omitting_pool (om : A→Bool) {k : ℕ} (z : Fin k→A×A)
    (split : ∀ j,om (z j).1≠om (z j).2) :
    ∃! a : Fin k→Fin 2, ∀ j,om (oriented (z j) (a j))=true := by
  refine ⟨fun j=>omitSide om (z j),?_,?_⟩
  · intro j
    exact (split_pick_iff om (z j) _ (split j)).mpr rfl
  · intro a H
    funext j
    exact (split_pick_iff om (z j) _ (split j)).mp (H j)

noncomputable def selectedHighSide (eps U : ℝ) (x : A→ℝ) (z : A×A) : Fin 2 := by
  classical
  exact if high eps U (x z.1) then 0 else 1

/-- In an all-marked split cell, the unique omitting pool uses the actual
high-rate arm at the distinguished return precisely on high-sole omission. -/
theorem unique_pool_selects_high_iff (eps U : ℝ) (x : A→ℝ) (om : A→Bool)
    (z : A×A) (M : markedSplit eps U x om z) :
    omitSide om z=selectedHighSide eps U x z ↔ highSole eps U x om z := by
  classical
  rcases M with ⟨M,S⟩
  rcases M with ⟨H,L⟩|⟨L,H⟩
  · have B : ¬high eps U (x z.2) := fun G=>(not_lt_of_ge L.2) G.1
    unfold selectedHighSide
    rw [if_pos H]
    cases F : om z.1 <;> cases G : om z.2
    · exact (S (F.trans G.symm)).elim
    · simp [omitSide,F,G,highSole,H,L,B]
    · simp [omitSide,F,G,highSole,H,L,B]
    · exact (S (F.trans G.symm)).elim
  · have B : ¬high eps U (x z.1) := fun G=>(not_lt_of_ge L.2) G.1
    unfold selectedHighSide
    rw [if_neg B]
    cases F : om z.1 <;> cases G : om z.2
    · exact (S (F.trans G.symm)).elim
    · simp [omitSide,F,G,highSole,H,L,B]
    · simp [omitSide,F,G,highSole,H,L,B]
    · exact (S (F.trans G.symm)).elim

end FranklV22YZExteriorActualUniqueOmittingPool
#print axioms FranklV22YZExteriorActualUniqueOmittingPool.literal_single_omitting_pool
#print axioms FranklV22YZExteriorActualUniqueOmittingPool.unique_pool_selects_high_iff
