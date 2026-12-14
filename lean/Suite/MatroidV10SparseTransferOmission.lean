import Suite.MatroidV10RigidityLoads

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E V C : Type} [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Among the k choices of a color to omit, a contacted transferable
    label can become missed at most once. This is the literal incidence
    count behind the averaging bound following exact_sparse Eq. (7). -/
theorem contacted_pair_missed_after_at_most_one_omission
    (A T : Finset V) (color : V → C)
    (hColor : Set.InjOn color (↑A : Set V))
    (hHit : ¬Disjoint A T) :
    (A.filter (fun v => Disjoint (A.filter (fun w => color w≠color v))
      (T.filter (fun w => color w≠color v)))).card≤1 := by
  classical
  obtain ⟨u,huA,huT⟩ := Finset.not_disjoint_iff.mp hHit
  have hSub :
      A.filter (fun v => Disjoint (A.filter (fun w => color w≠color v))
        (T.filter (fun w => color w≠color v))) ⊆ {u} := by
    intro v hv
    obtain ⟨hvA,hd⟩ := Finset.mem_filter.mp hv
    apply Finset.mem_singleton.mpr
    apply hColor hvA huA
    apply Classical.byContradiction
    intro hh
    have hne : color u≠color v := Ne.symm hh
    exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨huA,hne⟩)
      (Finset.mem_filter.mpr ⟨huT,hne⟩)
  exact (Finset.card_le_card hSub).trans (by simp)

/-- Exact weighted effect of uniform omission, including repeated contacts
    through multiple slots and arbitrary positive label weights. -/
theorem sparse_transfer_uniform_omission_bound
    (Q T : Finset E) (ed : E → Finset V) (color : V → C)
    (k : ℕ) (hk : 0<k)
    (hCard : ∀ e∈Q,(ed e).card=k)
    (hCol : ∀ e∈Q, Set.InjOn color (↑(ed e) : Set V))
    (x : E → ℝ) (hQ : ∀ e∈Q,0≤x e) (hT : ∀ t∈T,0≤x t)
    (a : ℝ) (hContact : ∀ t∈T, a≤rankLoad x (Q.filter (fun e => ¬Disjoint (ed e) (ed t)))) :
    let Y := rankLoad x Q
    let Z := rankLoad x T
    (∑ e ∈ Q,x e*(∑ v ∈ ed e,rankLoad x
      (T.filter (fun t => Disjoint ((ed e).filter (fun w => color w≠color v))
        ((ed t).filter (fun w => color w≠color v))))))≤
      ((k:ℝ)*Y-((k:ℝ)-1)*a)*Z := by
  classical
  dsimp only
  let bad (e t : E) (v : V) :=
    Disjoint ((ed e).filter (fun w => color w≠color v)) ((ed t).filter (fun w => color w≠color v))
  let l (e t : E) := ((ed e).filter (bad e t)).card
  have hCount (e : E) (he : e∈Q) (t : E) :
      (l e t:ℝ)≤(k:ℝ)-(if ¬Disjoint (ed e) (ed t) then (k:ℝ)-1 else 0) := by
    by_cases h : ¬Disjoint (ed e) (ed t)
    · rw [if_pos h,sub_sub_cancel]
      exact_mod_cast contacted_pair_missed_after_at_most_one_omission (ed e) (ed t) color (hCol e he) h
    · rw [if_neg h,sub_zero]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (hCard e he)
  have hSwap (e : E) :
      (∑ v ∈ ed e,rankLoad x (T.filter (fun t => bad e t v))) =
        ∑ t ∈ T,(l e t:ℝ)*x t := by
    simp only [rankLoad,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (∑ e ∈ Q,x e*(∑ v ∈ ed e,rankLoad x (T.filter (fun t => bad e t v)))) ≤ _
  simp_rw [hSwap,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold rankLoad
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have hLocal : (∑ e ∈ Q,x e*((l e t:ℝ)*x t)) =
      (∑ e ∈ Q,x e*(l e t:ℝ))*x t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hLocal]
  apply mul_le_mul_of_nonneg_right _ (hT t ht)
  have hB := Finset.sum_le_sum (s := Q) (fun e he =>
    mul_le_mul_of_nonneg_left (hCount e he t) (hQ e he))
  have hB' :
      (∑ e ∈ Q,x e*((k:ℝ)-(if ¬Disjoint (ed e) (ed t) then (k:ℝ)-1 else 0))) =
        (k:ℝ)*(∑ e ∈ Q,x e)-((k:ℝ)-1)*rankLoad x (Q.filter (fun e => ¬Disjoint (ed e) (ed t))) := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,rankLoad,Finset.sum_filter]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _; ring
    · apply Finset.sum_congr rfl
      intro e _
      by_cases h : ¬Disjoint (ed e) (ed t) <;> simp [h,mul_comm]
  rw [hB'] at hB
  have hC := mul_le_mul_of_nonneg_left (hContact t ht)
    (sub_nonneg.mpr (show (1:ℝ)≤k by exact_mod_cast (show 1≤k from hk)))
  exact hB.trans (sub_le_sub_left hC _)

#print axioms contacted_pair_missed_after_at_most_one_omission
#print axioms sparse_transfer_uniform_omission_bound
end
end MatroidBounds
