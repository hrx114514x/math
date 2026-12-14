import Suite.MatroidV10PrivateDirectionPacking
open scoped BigOperators
namespace MatroidBounds
section
variable {V : Type} [DecidableEq V]

/-- Fractional variables in one integral-mass block admit disjoint
pairs covering all except at most one coordinate. -/
theorem private_disjoint_pairs_in_block (S : Finset V) :
    ∃ D : Finset (Finset V), D ⊆ S.powerset ∧
      (∀ A∈D,A.card=2) ∧ Set.PairwiseDisjoint (↑D : Set (Finset V)) id ∧
      S.card≤2*D.card+1 := by
  classical
  refine Finset.strongInductionOn S ?_
  intro U ih
  by_cases h : 1<U.card
  · obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp h
    let P := ({a,b} : Finset V)
    have hPU : P⊆U := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
    have hP : P.card=2 := by simp [P,hab]
    let B := U\P
    have hBU : B⊆U := Finset.sdiff_subset
    have hB : B⊂U := Finset.ssubset_iff_subset_ne.mpr ⟨hBU,fun hEq =>
      (Finset.mem_sdiff.mp (show a∈B from hEq.symm ▸ ha)).2 (by simp [P])⟩
    obtain ⟨D,hD,hPair,hDis,hCard⟩ := ih B hB
    have hDs (A : Finset V) (hA : A∈D) : A⊆B := Finset.mem_powerset.mp (hD hA)
    have hAP : a∈P := Finset.mem_insert_self _ _
    have hNone : P∉D := fun hp => (Finset.mem_sdiff.mp (hDs P hp hAP)).2 hAP
    refine ⟨insert P D,?_,?_,?_,?_⟩
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl|hA
      · exact Finset.mem_powerset.mpr hPU
      · exact Finset.mem_powerset.mpr ((hDs A hA).trans hBU)
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl|hA
      · exact hP
      · exact hPair A hA
    · intro A hA A' hA' hne
      have hd (C : Finset V) (hC : C∈D) : Disjoint P C :=
        Finset.disjoint_left.mpr (fun v hp hc => (Finset.mem_sdiff.mp (hDs C hC hc)).2 hp)
      change A∈insert P D at hA
      change A'∈insert P D at hA'
      rcases Finset.mem_insert.mp hA with hA|hA
      · subst A
        rcases Finset.mem_insert.mp hA' with hA'|hA'
        · subst A'
          exact False.elim (hne rfl)
        · exact hd A' hA'
      · rcases Finset.mem_insert.mp hA' with hA'|hA'
        · subst A'
          exact (hd A hA).symm
        · exact hDis hA hA' hne
    · have hC := Finset.card_sdiff_add_card_eq_card hPU
      change B.card+P.card=U.card at hC
      rw [hP] at hC
      rw [Finset.card_insert_of_not_mem hNone]
      omega
  · exact ⟨∅,by simp,by simp,by simp,by simp; omega⟩

/-- Consequently every block with at least two fractional coordinates
has at least a third as many disjoint pair directions. -/
theorem private_block_direction_density (S : Finset V) (hS : 2≤S.card) :
    ∃ D : Finset (Finset V), D ⊆ S.powerset ∧
      (∀ A∈D,A.card=2) ∧ Set.PairwiseDisjoint (↑D : Set (Finset V)) id ∧
      S.card≤3*D.card := by
  obtain ⟨D,hD,hTwo,hDis,hC⟩ := private_disjoint_pairs_in_block S
  exact ⟨D,hD,hTwo,hDis,by omega⟩

#print axioms private_disjoint_pairs_in_block
#print axioms private_block_direction_density
end
end MatroidBounds
