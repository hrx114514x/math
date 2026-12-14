import Suite.FKSRetainBudgetCatalogueSum
import Suite.FKSGroupIncidence

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

theorem ActualStarPartition.mem_two_iff {F : Type} [DecidableEq F] [Fintype F]
    {edges : F → Finset V} (S : ActualStarPartition edges) (e : F) :
    e ∈ S.two ↔ (edges e).card = 2 := by
  refine ⟨fun he => (S.two_form e he).1,fun he => ?_⟩
  have H := S.partition.symm ▸ Finset.mem_univ e
  rcases Finset.mem_union.mp H with HH | H₁
  · rcases Finset.mem_union.mp HH with H₀ | H₁
    · exact H₀
    · have H := (S.high_center e H₁).1
      omega
  · have H := (S.high_avoid e H₁).1
    omega

theorem leaf_of_actual_pair_unique (c l v : V) (hl : l ≠ c) (hv : v ≠ c)
    (h : ({c,l} : Finset V) = {c,v}) : l = v := by
  have H : l ∈ ({c,v} : Finset V) := by rw [← h]; simp
  exact (by simpa [hl] using H : l = v)

theorem BlockerAssignment.covered_catalogue_clients_eq
    (a : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (a.partLabel c))
    (f : E) (hf : Sum.inl f ∈ B.stars) (coverers : Finset E) :
    coveredGroupClients a c f (B.center (Sum.inl f)) coverers =
      (B.leafEdges (Sum.inl f) hf).filter (fun e => B.leaf e ∈ coverers.biUnion ed) := by
  classical
  ext e
  rw [mem_coveredGroupClients, Finset.mem_filter, B.mem_leafEdges]
  constructor
  · rintro ⟨hs, v,hv,hne,he⟩
    have he2 : (ed e).card = 2 := by rw [he]; simp [Ne.symm hne]
    have H : B.isLeaf e := by
      have hf' : a.partLabel c e ∈ B.stars := hs.symm ▸ hf
      exact ⟨hf',((B.star ⟨a.partLabel c e,hf'⟩).mem_two_iff ⟨e,rfl⟩).mpr he2⟩
    have hpair := (B.leaf_form e H).2
    rw [hs,he] at hpair
    have hne' : B.leaf e ≠ B.center (Sum.inl f) := by
      intro eq
      have Hbad := hpair
      rw [eq] at Hbad
      have hca := congrArg Finset.card Hbad
      simp [Ne.symm hne] at hca
    have hEq := leaf_of_actual_pair_unique _ _ _ hne' hne hpair
    exact ⟨⟨H,hs⟩,hEq.symm ▸ hv⟩
  · rintro ⟨⟨hl,hs⟩,hv⟩
    have h2 := B.leaf_form e hl
    rw [hs] at h2
    have hne : B.leaf e ≠ B.center (Sum.inl f) := by
      intro eq
      rw [eq] at h2
      have H := congrArg Finset.card h2.2
      simp [h2.1] at H
    exact ⟨hs,B.leaf e,hv,hne,h2.2.symm⟩

#print axioms ActualStarPartition.mem_two_iff
#print axioms BlockerAssignment.covered_catalogue_clients_eq
end
end FKS
