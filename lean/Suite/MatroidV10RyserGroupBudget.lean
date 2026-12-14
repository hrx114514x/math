import Suite.MatroidV10RyserFinish
import Suite.MatroidV10GroupBudget

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C P : Type} [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V]

/-- The actual clipped intersecting-group bound in Eq. (6): all groups are
    clipped together against the same slot fibers, then the genuine
    fractional intersecting theorem is applied to each finite group. -/
theorem contracted_group_budget (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (A : Finset P) (grp : P → Finset E)
    (hdis : Set.PairwiseDisjoint (↑A : Set P) grp)
    (edge : E → Finset V) (col : V → C) (c₀ c₁ : C) (hc : c₀ ≠ c₁)
    (k : ℕ) (hk : 1 < k)
    (hEdge : ∀ e ∈ A.biUnion grp, (edge e).card = k)
    (hColor : ∀ e ∈ A.biUnion grp, ∀ c : C, ∃! v, v ∈ edge e ∧ col v = c)
    (hi : ∀ f ∈ A, ∀ e ∈ grp f, ∀ g ∈ grp f, ∃ v, v ∈ edge e ∧ v ∈ edge g) :
    (∑ f ∈ A, rankLoad x (grp f)) ≤ (A.card : ℝ)*((k-1 : ℕ):ℝ) +
      ∑ v : V, max 0 (rankLoad x ((A.biUnion grp).filter (fun e => v ∈ edge e)) - 1) := by
  classical
  let slot (v : V) := (A.biUnion grp).filter (fun e => v ∈ edge e)
  apply clipped_disjoint_group_budget x hx Finset.univ slot A grp hdis
    (fun v _ => Finset.filter_subset _ _) _
  intro y hy hslots f hf
  let F : Type := {e : E // e ∈ grp f}
  letI : Fintype F := Fintype.ofFinset (grp f) (fun _ => Iff.rfl)
  let ed (e : F) := edge e.val
  let w (e : F) := y e.val
  have hb (e : F) : e.val ∈ A.biUnion grp := Finset.mem_biUnion.mpr ⟨f,hf,e.property⟩
  have hRow (v : V) :
      rankLoad w (FKS.vertexRow ed v) =
        rankLoad y ((grp f).filter (fun e => v ∈ edge e)) := by
    unfold rankLoad FKS.vertexRow
    rw [Finset.sum_filter,Finset.sum_filter]
    have hu : (Finset.univ : Finset F) = (grp f).subtype (fun e => e ∈ grp f) := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_subtype, true_iff]
      exact (@Finset.mem_subtype E (fun e => e ∈ grp f) _ (grp f) e).2 e.property
    rw [hu,Finset.sum_subtype_eq_sum_filter (fun e : E => if v ∈ edge e then y e else 0)]
    simp [Finset.filter_eq_self.mpr (fun _ h => h)]
  have hbRow (v : V) : rankLoad w (FKS.vertexRow ed v) ≤ 1 := by
    rw [hRow]
    apply le_trans _ (hslots v (Finset.mem_univ _))
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hy e)
    intro e he
    obtain ⟨h0,h1⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hb ⟨e,h0⟩,h1⟩
  have h := fractional_ryser_intersecting ed col c₀ c₁ hc k hk
    (fun e => hEdge e.val (hb e)) (fun e => hColor e.val (hb e))
    (fun e g => hi f hf e.val e.property g.val g.property)
    w ⟨fun e => hy e.val,hbRow⟩
  have hu : (Finset.univ : Finset F) = (grp f).subtype (fun e => e ∈ grp f) := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_subtype, true_iff]
    exact (@Finset.mem_subtype E (fun e => e ∈ grp f) _ (grp f) e).2 e.property
  change (∑ e : F, y e.val) ≤ _ at h
  rw [hu,Finset.sum_subtype_eq_sum_filter y] at h
  simpa [rankLoad,Finset.filter_eq_self.mpr (fun _ h => h)] using h

#print axioms contracted_group_budget
end
end MatroidBounds
