import Suite.FKSEqualityPlaneIncidence

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem hit_set_incidence_sum (ed : E → Finset V) (S : Finset V) :
    (∑ e : E,(S ∩ ed e).card) = ∑ v ∈ S,(vertexRow ed v).card := by
  classical
  calc
    _ = ∑ e : E, ∑ v ∈ S, if v ∈ ed e then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp [vertexRow]

/-- Even if unused vertices are permitted in a candidate transversal,
a transversal of size at most k consists of exactly k used points. -/
theorem min_hit_set_has_only_used_points (ed : E → Finset V) (k : ℕ)
    (hSize : Fintype.card E = k*(k-1)+1)
    (hDeg : ∀ v, v ∈ usedVertices ed → (vertexRow ed v).card = k)
    (S : Finset V) (hS : S.card ≤ k) (hhit : ∀ e, (S ∩ ed e).Nonempty) :
    S.card=k ∧ S ⊆ usedVertices ed := by
  classical
  let U := usedVertices ed
  let R := S.filter (fun v => v ∈ U)
  have hrow (v : V) : (vertexRow ed v).card = if v ∈ U then k else 0 := by
    by_cases hv : v ∈ U
    · rw [if_pos hv]
      exact hDeg v hv
    · rw [if_neg hv]
      apply Finset.card_eq_zero.mpr
      exact Finset.not_nonempty_iff_eq_empty.mp (fun H => hv ((vertexRow_nonempty_iff_used ed v).mp H))
  have H : (∑ e : E,(1:ℕ)) ≤ ∑ e : E,(S ∩ ed e).card :=
    Finset.sum_le_sum (fun e _ => Finset.card_pos.mpr (hhit e))
  have Hsum : (∑ v ∈ S,(vertexRow ed v).card) = R.card*k := by
    simp_rw [hrow]
    rw [← Finset.sum_filter]
    simp [R]
  have HC : k*(k-1)+1 ≤ R.card*k := calc
    _ = Fintype.card E := hSize.symm
    _ = ∑ _e : E, (1:ℕ) := by simp
    _ ≤ ∑ e : E, (S ∩ ed e).card := H
    _ = ∑ v ∈ S, (vertexRow ed v).card := hit_set_incidence_sum ed S
    _ = _ := Hsum
  have hr : k ≤ R.card := by
    by_contra! Hk
    have Hl : R.card ≤ k-1 := by omega
    have Hlt := Nat.mul_le_mul_right k Hl
    rw [Nat.mul_comm (k-1) k] at Hlt
    exact Nat.not_succ_le_self _ (HC.trans Hlt)
  have hrS : R.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hrE : R = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hS.trans hr)
  refine ⟨le_antisymm hS (hr.trans hrS),fun v hv => ?_⟩
  exact (Finset.mem_filter.mp (show v ∈ R from hrE.symm ▸ hv)).2

/-- Any k-point transversal of the projective incidence design is an
actual line, using the k−1 other lines through a point on the chosen
line but outside the transversal. -/
theorem projective_k_hit_set_is_line (ed : E → Finset V) (k : ℕ)
    (hk : 2 ≤ k) (hEd : ∀ e, (ed e).card = k)
    (hSize : Fintype.card E = k*(k-1)+1)
    (hPair : ∀ e f, e ≠ f → (ed e ∩ ed f).card=1)
    (hDeg : ∀ v, v ∈ usedVertices ed → (vertexRow ed v).card=k)
    (hUnique : ∀ v w, v ∈ usedVertices ed → w ∈ usedVertices ed → v ≠ w →
      ∃! e, v ∈ ed e ∧ w ∈ ed e)
    (S : Finset V) (hS : S.card ≤ k) (hhit : ∀ e, (S ∩ ed e).Nonempty) :
    ∃ e, ed e = S := by
  classical
  obtain ⟨hScard,hU⟩ := min_hit_set_has_only_used_points ed k hSize hDeg S hS hhit
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  obtain ⟨f,hf,_⟩ := hUnique a b (hU ha) (hU hb) hab
  by_cases Hf : ed f = S
  · exact ⟨f,Hf⟩
  have hn : ¬ ed f ⊆ S := fun H => Hf (Finset.eq_of_subset_of_card_le H (by rw [hScard,hEd]))
  obtain ⟨v,hv,hvout⟩ := Finset.not_subset.mp hn
  let R := (vertexRow ed v).erase f
  let hit (g : E) : V := (hhit g).choose
  have hp (g : E) : hit g ∈ S ∧ hit g ∈ ed g := Finset.mem_inter.mp (hhit g).choose_spec
  have hMap (g : E) (hg : g ∈ R) : hit g ∈ S \ ed f := by
    have hvG := (Finset.mem_filter.mp (Finset.mem_erase.mp hg).2).2
    have HG := two_lines_intersection_at_given_point ed hPair g f (Finset.mem_erase.mp hg).1 v hvG hv
    refine Finset.mem_sdiff.mpr ⟨(hp g).1,fun H => ?_⟩
    have HT := Finset.mem_inter.mpr ⟨(hp g).2,H⟩
    rw [HG] at HT
    exact hvout ((Finset.mem_singleton.mp HT) ▸ (hp g).1)
  have inj : Set.InjOn hit (R : Set E) := by
    intro g hg j hj hEq
    by_cases hd : g = j
    · exact hd
    exfalso
    have hvg := (Finset.mem_filter.mp (Finset.mem_erase.mp (show g ∈ R from hg)).2).2
    have hvj := (Finset.mem_filter.mp (Finset.mem_erase.mp (show j ∈ R from hj)).2).2
    have HI := two_lines_intersection_at_given_point ed hPair g j hd v hvg hvj
    have Hhit : hit g ∈ ed g ∩ ed j :=
      Finset.mem_inter.mpr ⟨(hp g).2,hEq.symm ▸ (hp j).2⟩
    rw [HI] at Hhit
    exact hvout ((Finset.mem_singleton.mp Hhit) ▸ (hp g).1)
  have Hsub : R.image hit ⊆ S \ ed f := by
    intro w hw
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hw
    exact hMap g hg
  have Hcard : R.card=k-1 := by
    have hrow : f ∈ vertexRow ed v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
    have hu : v ∈ usedVertices ed := Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hv⟩
    unfold R
    rw [Finset.card_erase_of_mem hrow,hDeg v hu]
  have Htwo : 2 ≤ (S ∩ ed f).card := Finset.one_lt_card_iff.mpr
    ⟨a,b,Finset.mem_inter.mpr ⟨ha,hf.1⟩,Finset.mem_inter.mpr ⟨hb,hf.2⟩,hab⟩
  have Hdiff := Finset.card_sdiff_add_card_inter S (ed f)
  have Hle := Finset.card_le_card Hsub
  rw [Finset.card_image_of_injOn inj,Hcard] at Hle
  omega

#print axioms min_hit_set_has_only_used_points
#print axioms projective_k_hit_set_is_line
end
end FKS
