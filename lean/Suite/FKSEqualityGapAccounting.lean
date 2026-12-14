import Suite.FKSEqualitySingletonStrict

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

/-- The exact version of the partition baseline retains the strict
ordinary singleton gain omitted in the existence proof. -/
theorem BlockerAssignment.partition_baseline_with_gap
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) :
    let label := a.partLabel c
    let y := edgeMass ed x
    let fee e : ℝ := open Classical in
      if a.retained c e then 0 else 1/3 + linearSurcharge ed e
    let deficit f := orderedPartCost ed x label (Sum.inl f) -
        (1 - cliqueMass label y (Sum.inl f))/3
    let gain e : ℝ := open Classical in if a.retained c e then 0 else ((ed e).card-1 : ℝ)*(y e)^2
    internalCost label ed x = ((s.card:ℝ) - ∑ e, y e)/3 +
        (∑ e, y e * fee e) + (∑ f ∈ s, deficit f) - ∑ e,gain e := by
  classical
  dsimp only
  let label := a.partLabel c
  let y := edgeMass ed x
  let L (e : E) := linearSurcharge ed e
  let R := a.retained c
  let F (f : E) : ℝ := cliqueMass label y (Sum.inl f)
  let A := orderedPartCost ed x label
  let B (f : E) := A (Sum.inl f) - (1 - F f)/3
  let G (e : E) := ((ed e).card-1 : ℝ)*(y e)^2
  have hp (e : E) : a.pivot e ∈ s := (Finset.mem_filter.mp (a.mem e)).1
  have hleft (f : E) (hf : f ∉ s) : A (Sum.inl f) = 0 := by
    apply orderedPartCost_empty
    intro e
    by_cases H : R e
    · intro HH
      have H' : a.pivot e = f := by
        simpa only [label,BlockerAssignment.partLabel,show a.retained c e from H,
          if_pos,Sum.inl.injEq] using HH
      exact hf (H' ▸ hp e)
    · simp only [label,BlockerAssignment.partLabel,if_neg (show ¬ a.retained c e from H)]
      exact Sum.inr_ne_inl
  have hright (f : E) : A (Sum.inr f) = if R f then 0 else L f * y f-G f := by
    by_cases H : R f
    · rw [if_pos H,show A (Sum.inr f) = 0 from by
        apply orderedPartCost_empty
        intro e
        by_cases K : R e
        · simp only [label,BlockerAssignment.partLabel,if_pos (show a.retained c e from K)]
          exact Sum.inl_ne_inr
        · intro HH
          have H' : e = f := by
            simpa only [label,BlockerAssignment.partLabel,if_neg (show ¬ a.retained c e from K),
              Sum.inr.injEq] using HH
          exact K (H'.symm ▸ H)]
    · rw [if_neg H]
      apply orderedPartCost_singleton_exact ed x label f _ (he f)
      intro e
      by_cases K : R e
      · simp only [label,BlockerAssignment.partLabel,if_pos (show a.retained c e from K),
          Sum.inl_ne_inr,false_iff]
        exact fun hh => H (hh ▸ K)
      · simp only [label,BlockerAssignment.partLabel,if_neg (show ¬ a.retained c e from K),
          Sum.inr.injEq]
  have hm : (∑ f ∈ s, F f) = ∑ e, if R e then y e else 0 := by
    unfold F cliqueMass
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : R e
    · rw [if_pos H]
      simp only [label,BlockerAssignment.partLabel,if_pos (show a.retained c e from H),Sum.inl.injEq]
      simp [eq_comm,hp e]
    · rw [if_neg H]
      simp [label,BlockerAssignment.partLabel,if_neg (show ¬ a.retained c e from H)]
  have hsum : internalCost label ed x = (∑ f ∈ s, A (Sum.inl f)) + ∑ f, A (Sum.inr f) := by
    rw [← sum_ordered_parts ed x label,Fintype.sum_sum_type]
    change (∑ f, A (Sum.inl f)) + _ = _
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ s) (fun f _ hf => hleft f hf)).symm
  have hb : (∑ f ∈ s, A (Sum.inl f)) =
      ∑ f ∈ s, B f + (((s.card:ℝ) - ∑ f ∈ s, F f)/3) := by
    dsimp only [B]
    simp only [← Finset.sum_div, Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  have hGap : (∑ f, A (Sum.inr f)) =
      (∑ f, if R f then 0 else L f*y f) - ∑ f, if R f then 0 else G f := by
    simp_rw [hright]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases H : R f <;> simp [H]
  have hc :
      (∑ e, y e * (if R e then 0 else 1/3 + L e)) =
      (∑ e, if R e then 0 else L e * y e) +
        ((∑ e, y e) - ∑ e, if R e then y e else 0)/3 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : R e <;> simp [H] <;> ring
  change internalCost label ed x = ((s.card:ℝ) - ∑ e, y e)/3 +
        (∑ e, y e * (if R e then 0 else 1/3 + L e)) + (∑ f ∈ s, B f) -
          ∑ e, if R e then 0 else G e
  rw [hsum,hb,hm,hc,hGap]
  ring

#print axioms BlockerAssignment.partition_baseline_with_gap
end
end FKS
