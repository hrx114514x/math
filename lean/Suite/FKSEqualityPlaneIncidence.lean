import Suite.FKSEqualityPlaneCounts

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def usedVertices (ed : E → Finset V) : Finset V := Finset.univ.biUnion ed

theorem vertexRow_nonempty_iff_used (ed : E → Finset V) (v : V) :
    (vertexRow ed v).Nonempty ↔ v ∈ usedVertices ed := by
  classical
  constructor
  · rintro ⟨e,he⟩
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  · intro h
    obtain ⟨e,_,hv⟩ := Finset.mem_biUnion.mp h
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩

theorem two_lines_intersection_at_given_point (ed : E → Finset V)
    (hpair : ∀ e f, e ≠ f → (ed e ∩ ed f).card=1)
    (e f : E) (h : e ≠ f) (v : V) (he : v ∈ ed e) (hf : v ∈ ed f) :
    ed e ∩ ed f = {v} := by
  have H : ({v} : Finset V) ⊆ ed e ∩ ed f := Finset.singleton_subset_iff.mpr
    (Finset.mem_inter.mpr ⟨he,hf⟩)
  exact (Finset.eq_of_subset_of_card_le H (by simp [hpair e f h])).symm

theorem degree_design_has_unique_line (ed : E → Finset V) (k : ℕ)
    (hEd : ∀ e, (ed e).card=k)
    (hPair : ∀ e f, e ≠ f → (ed e ∩ ed f).card=1)
    (hDeg : ∀ v, v ∈ usedVertices ed → (vertexRow ed v).card=k)
    (hSize : (usedVertices ed).card=k*(k-1)+1)
    (v w : V) (hv : v ∈ usedVertices ed) (hw : w ∈ usedVertices ed) (hvw : v ≠ w) :
    ∃! e, v ∈ ed e ∧ w ∈ ed e := by
  classical
  let R := vertexRow ed v
  let A (e : E) := (ed e).erase v
  have hd : R.toSet.PairwiseDisjoint A := by
    intro e he f hf hef
    apply Finset.disjoint_left.mpr
    intro z hze hzf
    have h1 := (Finset.mem_erase.mp hze)
    have h2 := (Finset.mem_erase.mp hzf)
    have hve := (Finset.mem_filter.mp (show e ∈ R from he)).2
    have hvf := (Finset.mem_filter.mp (show f ∈ R from hf)).2
    have HH := two_lines_intersection_at_given_point ed hPair e f hef v hve hvf
    have Hmem : z ∈ ed e ∩ ed f := Finset.mem_inter.mpr ⟨h1.2,h2.2⟩
    rw [HH] at Hmem
    exact h1.1 (Finset.mem_singleton.mp Hmem)
  have Hsub : R.biUnion A ⊆ (usedVertices ed).erase v := by
    intro z hz
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hne,hze⟩ := Finset.mem_erase.mp he
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,hze⟩⟩
  have Hcard : ((usedVertices ed).erase v).card = k*(k-1) := by
    rw [Finset.card_erase_of_mem hv,hSize]
    simp
  have HG : (R.biUnion A).card=k*(k-1) := by
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ _e ∈ R,(k-1) := by
        apply Finset.sum_congr rfl
        intro e he
        have hve := (Finset.mem_filter.mp (show e ∈ R from he)).2
        simp [A,Finset.card_erase_of_mem hve,hEd]
      _ = _ := by simp [show R.card=k from hDeg v hv]
  have Heq := Finset.eq_of_subset_of_card_le Hsub (by rw [Hcard,HG])
  have HwR : w ∈ R.biUnion A := by
    rw [Heq]
    exact Finset.mem_erase.mpr ⟨Ne.symm hvw,hw⟩
  obtain ⟨f,hfr,hfw⟩ := Finset.mem_biUnion.mp HwR
  have hvf := (Finset.mem_filter.mp hfr).2
  have hwf := (Finset.mem_erase.mp hfw).2
  refine ⟨f,⟨hvf,hwf⟩,fun f' H => ?_⟩
  by_cases hbad : f' = f
  · exact hbad
  · have HI := two_lines_intersection_at_given_point ed hPair f' f hbad v H.1 hvf
    have Hw : w ∈ ed f' ∩ ed f := Finset.mem_inter.mpr ⟨H.2,hwf⟩
    rw [HI] at Hw
    exact False.elim (hvw (Finset.mem_singleton.mp Hw).symm)

#print axioms degree_design_has_unique_line
end
end FKS
