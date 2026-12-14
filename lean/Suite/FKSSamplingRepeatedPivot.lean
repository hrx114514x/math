import Suite.FKSExchange

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def insertionMove (ed : E→Finset V) (s U : Finset E) : Finset E :=
  (s \ U.biUnion (blockers ed s)) ∪ U

theorem approximate_insertion_loss_bound (ed : E→Finset V) (h : E→ℝ) (s U : Finset E)
    (hne : ∀ e,(ed e).Nonempty) (delta : ℝ)
    (hTest : (∑ e∈insertionMove ed s U,h e)≤(∑ e∈s,h e)+delta) :
    (∑ e∈U,h e)≤(∑ e∈U.biUnion (blockers ed s),h e)+delta := by
  let B := U.biUnion (blockers ed s)
  have hB : B⊆s := fun f hf =>
    let ⟨e,_,hf'⟩ := Finset.mem_biUnion.mp hf
    (Finset.mem_filter.mp hf').1
  have hD : Disjoint (s \ B) U := by
    apply Finset.disjoint_left.mpr
    intro e hes heU
    obtain ⟨v,hv⟩ := hne e
    exact (Finset.mem_sdiff.mp hes).2 (Finset.mem_biUnion.mpr
      ⟨e,heU,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hes).1,
        fun h => (Finset.disjoint_left.mp h) hv hv⟩⟩)
  change (∑ e∈(s \ B)∪U,h e)≤(∑ e∈s,h e)+delta at hTest
  rw [Finset.sum_union hD,← Finset.sum_sdiff hB] at hTest
  exact (add_le_add_iff_left (∑ e∈s \ B,h e)).mp (by
    simpa only [add_assoc] using hTest)

/-- In an arbitrary nonempty joint insertion, a single common pivot
    is saved |U|−1 times relative to charging every client separately. -/
theorem repeated_pivot_joint_blocker_budget (ed : E→Finset V) (h : E→ℝ) (s U : Finset E)
    (hnon : ∀ e,0≤h e) (f : E) (hU : U.Nonempty)
    (hp : ∀ e∈U,f∈blockers ed s e) :
    (∑ e∈U.biUnion (blockers ed s),h e)+((U.card:ℝ)-1)*h f≤
      ∑ e∈U,∑ v∈blockers ed s e,h v := by
  classical
  let B (e : E) := (blockers ed s e).erase f
  let T := U.biUnion B
  have hf0 : f∉T := by
    intro hf
    obtain ⟨e,_,hf'⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_erase.mp hf').1 rfl
  have HE : U.biUnion (blockers ed s)=insert f T := by
    ext g
    constructor
    · intro hg
      obtain ⟨e,he,hb⟩ := Finset.mem_biUnion.mp hg
      by_cases H : g=f
      · exact Finset.mem_insert.mpr (Or.inl H)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨e,he,Finset.mem_erase.mpr ⟨H,hb⟩⟩))
    · intro hg
      rcases Finset.mem_insert.mp hg with rfl|h
      · obtain ⟨e,he⟩ := hU
        exact Finset.mem_biUnion.mpr ⟨e,he,hp e he⟩
      · obtain ⟨e,he,hb⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_biUnion.mpr ⟨e,he,(Finset.mem_erase.mp hb).2⟩
  have Hb (e : E) (he : e∈U) : (∑ v∈blockers ed s e,h v)=h f+∑ v∈B e,h v := by
    have H := Finset.sum_erase_add (blockers ed s e) h (hp e he)
    simpa only [B,add_comm] using H.symm
  rw [HE,Finset.sum_insert hf0,Finset.sum_congr rfl Hb,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have H := sum_biUnion_le_nonneg U B h hnon
  linarith only [H]

theorem approximate_common_pivot_deficit (ed : E→Finset V) (h : E→ℝ) (s U : Finset E)
    (hne : ∀ e,(ed e).Nonempty) (hnon : ∀ e,0≤h e)
    (f : E) (hU : U.Nonempty) (hp : ∀ e∈U,f∈blockers ed s e) (delta : ℝ)
    (hTest : (∑ e∈insertionMove ed s U,h e)≤(∑ e∈s,h e)+delta) :
    ((U.card:ℝ)-1)*h f≤(∑ e∈U,loss ed s h e)+delta := by
  have HC := repeated_pivot_joint_blocker_budget ed h s U hnon f hU hp
  have HT := approximate_insertion_loss_bound ed h s U hne delta hTest
  simp only [loss,Finset.sum_sub_distrib]
  linarith only [HC,HT]

#print axioms repeated_pivot_joint_blocker_budget
#print axioms approximate_common_pivot_deficit
end
end FKS
