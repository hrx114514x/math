import Suite.MatroidV22SparseStabilityRepair
import Suite.MatroidV10SparseStabilityLocal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- If two retained blocks each occupy more than half of every point
they use, they cannot share a slot in a unit-capacity color. -/
theorem sparse_stability_disjoint_occupied_slots
    (A B : Finset E) (hDis : Disjoint A B) (slot : E → V)
    (z : E → ℝ) (hz : ∀ e,0≤z e)
    (hUnit : ∀ v, rankLoad z (Finset.univ.filter (fun e => slot e=v))≤1)
    (hA : ∀ v∈A.image slot, 1/2 < rankLoad z (A.filter (fun e => slot e=v)))
    (hB : ∀ v∈B.image slot, 1/2 < rankLoad z (B.filter (fun e => slot e=v))) :
    Disjoint (A.image slot) (B.image slot) := by
  classical
  rw [Finset.disjoint_left]
  intro v hva hvb
  let A' := A.filter (fun e => slot e=v)
  let B' := B.filter (fun e => slot e=v)
  have hAB : Disjoint A' B' := by
    rw [Finset.disjoint_left] at hDis ⊢
    exact fun e he hf => hDis (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1
  have hSub : A'∪B'⊆Finset.univ.filter (fun e => slot e=v) := by
    intro e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp he with he|he
    · exact (Finset.mem_filter.mp he).2
    · exact (Finset.mem_filter.mp he).2
  have h : rankLoad z (A'∪B')≤1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hz e)).trans (hUnit v)
  unfold rankLoad at h
  rw [Finset.sum_union hAB] at h
  exact (not_le_of_gt (show 1 < rankLoad z A'+rankLoad z B' by
    have hhA : 1/2 < rankLoad z A' := hA v hva
    have hhB : 1/2 < rankLoad z B' := hB v hvb
    linarith)) h

/-- Total perturbation of merged line masses after deletion and a
coordinatewise weight increase. All line labels, even omitted lines, are
included in the norm. -/
theorem sparse_stability_merged_mass_transfer
    (S T : Finset E) (hT : T⊆S) (line : E → V) (target : V → ℝ)
    (x z : E → ℝ) (hz : ∀ e,0≤z e) (hzx : ∀ e,z e≤x e) :
    (∑ v : V, |rankLoad x (T.filter (fun e => line e=v))-target v|) ≤
      (∑ v : V, |rankLoad z (S.filter (fun e => line e=v))-target v|)+
      rankLoad z (S\T)+rankLoad (fun e => x e-z e) T := by
  classical
  let fiber (U : Finset E) (v : V) := U.filter (fun e => line e=v)
  have hFiberSum (w : E → ℝ) (U : Finset E) :
      (∑ v : V, rankLoad w (fiber U v)) = rankLoad w U := by
    unfold rankLoad fiber
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hPoint (v : V) :
      |rankLoad x (fiber T v)-target v| ≤
        |rankLoad z (fiber S v)-target v| + rankLoad z (fiber (S\T) v) +
        rankLoad (fun e => x e-z e) (fiber T v) := by
    have hUnion : fiber T v ∪ fiber (S\T) v = fiber S v := by
      ext e
      constructor
      · intro he
        rcases Finset.mem_union.mp he with he|he
        · exact Finset.mem_filter.mpr ⟨hT (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1,
            (Finset.mem_filter.mp he).2⟩
      · intro he
        obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
        by_cases h : e∈T
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he,h⟩,hv⟩)
    have hDis : Disjoint (fiber T v) (fiber (S\T) v) := by
      rw [Finset.disjoint_left]
      exact fun e h₁ h₂ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).2 (Finset.mem_filter.mp h₁).1
    have hZ : rankLoad z (fiber S v)=rankLoad z (fiber T v)+rankLoad z (fiber (S\T) v) := by
      unfold rankLoad
      rw [← hUnion,Finset.sum_union hDis]
    have hX : rankLoad (fun e => x e-z e) (fiber T v)=rankLoad x (fiber T v)-rankLoad z (fiber T v) := by
      simp [rankLoad,Finset.sum_sub_distrib]
    have ha : 0≤rankLoad z (fiber (S\T) v) := Finset.sum_nonneg (fun e _ => hz e)
    have hb : 0≤rankLoad (fun e => x e-z e) (fiber T v) := Finset.sum_nonneg (fun e _ => sub_nonneg.mpr (hzx e))
    have hId : rankLoad x (fiber T v)-target v = (rankLoad z (fiber S v)-target v) +
        (-rankLoad z (fiber (S\T) v))+rankLoad (fun e => x e-z e) (fiber T v) := by linarith only [hZ,hX]
    rw [hId]
    apply (abs_add_le _ _).trans
    linarith only [abs_add_le (rankLoad z (fiber S v)-target v) (-rankLoad z (fiber (S\T) v)),
      abs_neg (rankLoad z (fiber (S\T) v)), abs_of_nonneg ha,abs_of_nonneg hb]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hPoint v)
  simp only [Finset.sum_add_distrib, hFiberSum] at h
  exact h

#print axioms sparse_stability_disjoint_occupied_slots
#print axioms sparse_stability_merged_mass_transfer
end
end MatroidBounds
