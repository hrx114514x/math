import Suite.MatroidV22SparseLiteralStabilityBudget
import Suite.MatroidV10NoPlaneLocal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C] [Nonempty C]

/-- Geometric deficit in the actual residual parallel-class projection,
not in an unrelated hypergraph input. -/
theorem sparse_literal_residual_no_plane_deficit
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r) (P Q : Finset E)
    (z : E→ℝ) (hz : ∀ a,0≤z a)
    (hFeas : ∀ c S,(∀ e∈S,finiteContractRank (r c) P {e}=1) →
      rankLoad z S≤finiteContractRank (r c) P S)
    (hOut : ∀ e∈Q,∀ c,finiteContractRank (r c) P {e}=1)
    (hMeet : ∀ e∈Q,∀ a∈Q,∃ c,finiteContractRank (r c) P {e,a}≤1)
    (d : ℕ) (hd : 2≤d) (hK : Fintype.card C=d+1) (hNo : ¬HasFiniteProjectivePlane d) :
    1/(2*(d:ℝ)-1)≤(d:ℝ)-rankLoad z Q := by
  classical
  obtain ⟨V,hFV,hDV,ed,col,hMatch,hCard,hInter,hCap⟩ :=
    sparse_literal_residual_slot_atlas r hr P z hFeas
  letI : Fintype V := hFV
  letI : DecidableEq V := hDV
  let A := {e // e∈Q}
  letI : Fintype A := Fintype.ofFinset Q (fun _ => Iff.rfl)
  let edge (e : A) := ed e.val
  let w (e : A) := z e.val
  have hC (e : A) : (edge e).card=d+1 := by
    unfold edge
    rw [hCard,Finset.filter_eq_self.mpr (fun c _ => hOut e.val e.property c),Finset.card_univ,hK]
  have hM (e : A) (c : C) : ∃! v,v∈edge e ∧ col v=c :=
    (hMatch e.val c).mpr (hOut e.val e.property c)
  have hI (e f : A) : ∃ v,v∈edge e ∧ v∈edge f := by
    obtain ⟨c,hc⟩ := hMeet e.val e.property f.val f.property
    obtain ⟨v,hv,hw,_⟩ := (hInter e.val f.val c).mpr ⟨hOut e.val e.property c,hOut f.val f.property c,hc⟩
    exact ⟨v,hv,hw⟩
  have hW : w∈FKS.fracSet edge := by
    refine ⟨fun a => hz a.val,?_⟩
    intro v
    change rankLoad w (FKS.vertexRow edge v)≤1
    have hh : FKS.vertexRow edge v=(Q.filter (fun e => v∈ed e)).subtype (fun e => e∈Q) := by
      ext a
      rw [@Finset.mem_subtype E (fun e => e∈Q) _ (Q.filter (fun e => v∈ed e)) a]
      simp only [FKS.vertexRow,Finset.mem_filter,Finset.mem_univ,true_and,edge]
      exact ⟨fun h => ⟨a.property,h⟩,And.right⟩
    rw [hh,rankLoad]
    change (∑ a∈(Q.filter (fun e => v∈ed e)).subtype (fun e => e∈Q),z a.val)≤1
    rw [Finset.sum_subtype_eq_sum_filter z]
    rw [Finset.filter_eq_self.mpr (fun e he => (Finset.mem_filter.mp he).1)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
      (Finset.subset_univ _)) (fun e _ _ => hz e)).trans (hCap v)
  have hh := partite_group_deficit_without_plane edge col d hd hK hC hM hI w hW hNo
  rw [← Finset.attach_eq_univ (s := Q)] at hh
  change 1/(2*(d:ℝ)-1)≤(d:ℝ)-(∑ e∈Q.attach,z e.val) at hh
  rw [Finset.sum_attach] at hh
  exact hh

#print axioms sparse_literal_residual_no_plane_deficit
end
end MatroidBounds
