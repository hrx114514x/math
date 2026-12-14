import Suite.FKSPartitionRetained

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C] [Fintype C]

def linearSurcharge (ed : E → Finset V) (e : E) : ℝ :=
  ((ed e).card : ℝ) * discount (ed e).card - 1

def orderedPartCost (ed : E → Finset V) (x : E → ℝ) (label : E → C) (c : C) : ℝ :=
  (∑ e, if label e = c then linearSurcharge ed e * edgeMass ed x e else 0) +
    ∑ e, ∑ f, if label e = c ∧ label f = c then
      meetingTerm ed x e f - overlapTerm ed x e f else 0

theorem sum_ordered_parts (ed : E → Finset V) (x : E → ℝ) (label : E → C) :
    (∑ c, orderedPartCost ed x label c) = internalCost label ed x := by
  classical
  have pick (a : C) (k : ℝ) : (∑ c : C, if a = c then k else 0) = k := by
    simp [eq_comm]
  have hp (a b : C) (k : ℝ) :
      (∑ c : C, if a = c ∧ b = c then k else 0) = if a = b then k else 0 := by
    by_cases h : a=b
    · subst b
      simp only [and_self, if_true]
      exact pick a k
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro c _
      exact if_neg (fun H => h (H.1.trans H.2.symm))
  unfold orderedPartCost internalCost
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp_rw [pick]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  exact hp _ _ _

theorem orderedPartCost_empty (ed : E → Finset V) (x : E → ℝ) (label : E → C) (c : C)
    (hn : ∀ e, label e ≠ c) : orderedPartCost ed x label c = 0 := by
  simp [orderedPartCost,hn]

theorem singleton_ordered_cost_le (ed : E → Finset V) (x : E → ℝ) (label : E → C)
    (he : ∀ e, (ed e).Nonempty) (e : E) (c : C)
    (hsing : ∀ f, label f = c ↔ f = e) :
    orderedPartCost ed x label c ≤ linearSurcharge ed e * edgeMass ed x e := by
  classical
  have ov : overlap ed e e = (ed e).card := by simp [overlap]
  have ho : overlapTerm ed x e e = ((ed e).card : ℝ) * (edgeMass ed x e)^2 := by
    unfold overlapTerm edgeMass
    rw [ov]
    ring
  have hm : meetingTerm ed x e e = (edgeMass ed x e)^2 := by
    simp [meetingTerm,he,pow_two]
  have H : (1 : ℝ) ≤ (ed e).card := by
    exact_mod_cast (Finset.card_pos.mpr (he e))
  have hpoint (f : E) :
      (∑ g, if f = e ∧ g = e then meetingTerm ed x f g - overlapTerm ed x f g else 0) =
        if f = e then meetingTerm ed x e e - overlapTerm ed x e e else 0 := by
    by_cases hh : f = e <;> simp [hh]
  unfold orderedPartCost
  simp_rw [hsing,hpoint]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,hm,ho]
  have M := mul_nonneg (sub_nonneg.mpr H) (sq_nonneg (edgeMass ed x e))
  nlinarith only [M]

variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

/-- The actual one-pivot-per-part baseline and one ordinary charge per
unretained edge. Deficits are defined for the original retained cliques;
this theorem imposes no bound on them. -/
theorem BlockerAssignment.partition_baseline
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) :
    let label := a.partLabel c
    let y := edgeMass ed x
    let fee e : ℝ := open Classical in
      if a.retained c e then 0 else 1/3 + linearSurcharge ed e
    let deficit f := orderedPartCost ed x label (Sum.inl f) -
        (1 - cliqueMass label y (Sum.inl f))/3
    internalCost label ed x ≤ ((s.card:ℝ) - ∑ e, y e)/3 +
        (∑ e, y e * fee e) + ∑ f ∈ s, deficit f := by
  classical
  dsimp only
  let label := a.partLabel c
  let y := edgeMass ed x
  let L (e : E) := linearSurcharge ed e
  let R := a.retained c
  let F (f : E) : ℝ := cliqueMass label y (Sum.inl f)
  let A := orderedPartCost ed x label
  let B (f : E) := A (Sum.inl f) - (1 - F f)/3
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
  have hright (f : E) : A (Sum.inr f) ≤ if R f then 0 else L f * y f := by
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
      apply singleton_ordered_cost_le ed x label he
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
  have hr := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun f _ => hright f)
  have hc :
      (∑ e, y e * (if R e then 0 else 1/3 + L e)) =
      (∑ e, if R e then 0 else L e * y e) +
        ((∑ e, y e) - ∑ e, if R e then y e else 0)/3 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : R e <;> simp [H] <;> ring
  change internalCost label ed x ≤ ((s.card:ℝ) - ∑ e, y e)/3 +
        (∑ e, y e * (if R e then 0 else 1/3 + L e)) + ∑ f ∈ s, B f
  rw [hsum,hb,hm,hc]
  linarith only [hr]

#print axioms sum_ordered_parts
#print axioms BlockerAssignment.partition_baseline
end
end FKS
