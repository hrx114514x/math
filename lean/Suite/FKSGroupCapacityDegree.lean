import Suite.FKSGroupCapacitySlotProbability

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E V U P : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]
variable {ed : E → Finset V} {cap : V→ℕ} {x : E→ℝ}

def projectedDegree (ed : E → Finset V) (m : Finset E) (v : V) : ℕ :=
  (m.filter (fun e => v∈ed e)).card

/-- A projected edge at an original vertex consumes a distinct actually
used clone at that vertex. This is stronger than only respecting the
total number available. -/
theorem CloneRefinement.projected_degree_le_used
    (C : CloneRefinement ed cap x U P) (m : Finset P) (hm : Matching C.cloned m) (v : V) :
    projectedDegree ed (m.image C.origin) v ≤
      ((m.biUnion C.cloned).filter (fun z => C.vertex z=v)).card := by
  classical
  let S := m.filter (fun p => v∈ed (C.origin p))
  have H : (m.image C.origin).filter (fun e => v∈ed e) = S.image C.origin := by
    ext e
    constructor
    · intro he
      obtain ⟨hpe,hpv⟩ := Finset.mem_filter.mp he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hpe
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpv⟩,rfl⟩
    · intro he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hp,hv⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hv⟩
  have hit (p : ↥S) : ∃ u∈C.cloned p.1,C.vertex u=v := by
    apply Finset.mem_image.mp
    rw [C.origin_proj]
    exact (Finset.mem_filter.mp p.2).2
  let g (p : ↥S) := (hit p).choose
  have hi : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    by_cases H : p.1=q.1
    · exact H
    · exfalso
      have HD := hm p.1 (Finset.mem_filter.mp p.2).1 q.1 (Finset.mem_filter.mp q.2).1 H
      have hp : g p∈C.cloned p.1 := (hit p).choose_spec.1
      have hq : g q∈C.cloned q.1 := (hit q).choose_spec.1
      exact Finset.disjoint_left.mp HD hp (hpq.symm ▸ hq)
  have hsub : ((Finset.univ : Finset ↥S).image g) ⊆
      (m.biUnion C.cloned).filter (fun z => C.vertex z=v) := by
    intro u hu
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨p.1,(Finset.mem_filter.mp p.2).1,(hit p).choose_spec.1⟩,
        (hit p).choose_spec.2⟩
  have H' := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at H'
  unfold projectedDegree
  rw [H,Finset.card_image_of_injOn _]
  · exact H'
  · intro p hp q hq hpq
    exact C.origin_injOn m hm (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq

/-- Omitting the special slot saves one full unit in the actual
projected degree upper bound. -/
theorem clone_projected_degree_without_special
    (B : V→ℕ) (C : CloneRefinement ed (fun v => B v+1) x (CapacityClone (fun v => B v+1)) P)
    (hC : C.vertex=Sigma.fst)
    (m : Finset P) (hm : Matching C.cloned m) (v : V)
    (H : (⟨v,0⟩ : CapacityClone (fun v => B v+1))∉m.biUnion C.cloned) :
    projectedDegree ed (m.image C.origin) v ≤ B v := by
  classical
  let U := (Finset.univ : Finset (CapacityClone (fun v => B v+1))).filter (fun z => z.1=v)
  let q : CapacityClone (fun v => B v+1) := ⟨v,0⟩
  have hg := C.projected_degree_le_used m hm v
  rw [hC] at hg
  have hsub : ((m.biUnion C.cloned).filter (fun z => z.1=v))⊆U.erase q := by
    intro z hz
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_erase.mpr ⟨fun hz => H (by change q∈m.biUnion C.cloned; rwa [← hz]),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  have hq : q∈U := by simp [q,U]
  have HE : (U.erase q).card = B v := by
    rw [Finset.card_erase_of_mem hq]
    unfold U
    rw [capacityClone_slots]
    simp
  exact hg.trans ((Finset.card_le_card hsub).trans_eq HE)

theorem probabilitySlotUnused_eq (cloned : P→Finset U) (p : Finset P→ℝ)
    (t : U) (hp : (∑ m,p m)=1) :
    (∑ m,if t∉m.biUnion cloned then p m else 0)=1-probabilitySlotUsed cloned p t := by
  classical
  have H : probabilitySlotUsed cloned p t+(∑ m,if t∉m.biUnion cloned then p m else 0)=1 := by
    rw [← hp,probabilitySlotUsed,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases H : t∈m.biUnion cloned <;> simp [H]
  linarith only [H]

#print axioms CloneRefinement.projected_degree_le_used
#print axioms clone_projected_degree_without_special
#print axioms probabilitySlotUnused_eq
end
end FKS
