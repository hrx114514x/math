import Suite.MatroidV10PrivateRoundingIteration
open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E G I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- From a real simultaneous local boundary move, the rest of the
private_slots rounding lemma is checked for the actual monomial families. -/
theorem private_rounding_from_local_boundary_move
    (A : G → Finset E) (vars : E → Finset V) (w : E → ℝ)
    (gvars : G → Finset V) (hOwn : ∀ g a,a∈A g → vars a⊆gvars g)
    (hw : ∀ g a,a∈A g → 0≤w a)
    (hLoad : ∀ g v,rankLoad w ((A g).filter (fun a => v∈vars a))≤1)
    (ε : ℝ) (hε : 0≤ε) (R : ℕ)
    (valid integral : (V → ℝ) → Prop)
    (fixed : (V → ℝ) → V → Prop)
    (tight : (V → ℝ) → Finset I)
    (hBox : ∀ y,valid y → ∀ v,0≤y v ∧ y v≤1)
    (hInt : ∀ y,integral y → ∀ v,fixed y v)
    (y : V → ℝ) (hy : valid y) :
    let value (g : G) (z : V → ℝ) := ∑ a ∈ A g,w a*(∏ v ∈ vars a,z v)
    let potential (g : G) (z : V → ℝ) := value g z+2*ε*(∑ v ∈ gvars g,(z v)^2)
    (∀ z,valid z → ¬integral z → ∃ z',
      valid z' ∧ tight z ⊂ tight z' ∧
      (∀ v,fixed z v → fixed z' v ∧ z' v=z v) ∧
      ∀ g,R<((gvars g).filter (fun v => ¬fixed z v)).card →
        potential g z≤potential g z') →
    ∃ Y,valid Y ∧ integral Y ∧ ∀ g,
      value g y-2*ε*(∑ v ∈ gvars g,(1-(y v)^2))-R≤value g Y := by
  classical
  dsimp only
  intro hMove
  let value (g : G) (z : V → ℝ) := ∑ a ∈ A g,w a*(∏ v ∈ vars a,z v)
  let potential (g : G) (z : V → ℝ) := value g z+2*ε*(∑ v ∈ gvars g,(z v)^2)
  obtain ⟨Y,hY,hYi,_,hG⟩ :=
    private_rounding_boundary_iteration valid integral fixed gvars tight potential R hInt hMove y hy
  refine ⟨Y,hY,hYi,?_⟩
  intro g
  obtain ⟨snap,hSnap,hFrac,hΦ,hF⟩ := hG g
  let z (v : V) := if v∈gvars g then min (snap v) (Y v) else snap v
  have hZ0 (v : V) : 0≤z v := by
    by_cases hv : v∈gvars g
    · simpa [z,hv] using le_min (hBox snap hSnap v).1 (hBox Y hY v).1
    · simpa [z,hv] using (hBox snap hSnap v).1
  have hZle (v : V) : z v≤snap v := by
    by_cases hv : v∈gvars g <;> simp [z,hv]
  have hZdiff : (∑ v : V,(snap v-z v))≤R := by
    let U := (gvars g).filter (fun v => ¬fixed snap v)
    have hTerm (v : V) : snap v-z v ≤ if v∈U then (1:ℝ) else 0 := by
      by_cases hv : v∈gvars g
      · by_cases hf : fixed snap v
        · simp [U,hv,hf,z,hF v hf]
        · simp only [U,Finset.mem_filter,hv,hf,true_and,not_false_eq_true,if_true]
          exact (sub_le_self _ (hZ0 v)).trans (hBox snap hSnap v).2
      · simp [U,hv,z]
    have hh : (∑ v : V,(snap v-z v))≤(∑ v : V,if v∈U then (1:ℝ) else 0) :=
      Finset.sum_le_sum (fun v _ => hTerm v)
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at hh
    have hCard : (U.card:ℝ)≤R := by exact_mod_cast hFrac
    exact hh.trans (by simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hCard)
  have hB := private_monomial_group_clip_loss (A g) vars w snap z (hw g)
    hZ0 (fun v => (hBox snap hSnap v).2) hZle (hLoad g)
  have hCost : value g snap-value g z≤R := hB.trans hZdiff
  have hMon : value g z≤value g Y := by
    apply Finset.sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (hw g a ha)
    apply Finset.prod_le_prod
    · intro v _; exact hZ0 v
    · intro v hv
      simp [z,hOwn g a ha hv]
  have hPenalty : (∑ v ∈ gvars g,(snap v)^2) - (∑ v ∈ gvars g,(y v)^2) ≤
      ∑ v ∈ gvars g,(1-(y v)^2) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro v _
    have hp := pow_le_pow_left₀ (hBox snap hSnap v).1 (hBox snap hSnap v).2 2
    simpa using sub_le_sub_right hp ((y v)^2)
  have hP := mul_le_mul_of_nonneg_left hPenalty (show 0≤2*ε by positivity)
  change value g y + 2*ε*(∑ v ∈ gvars g,(y v)^2) ≤
    value g snap + 2*ε*(∑ v ∈ gvars g,(snap v)^2) at hΦ
  change value g y-2*ε*(∑ v ∈ gvars g,(1-(y v)^2))-R≤value g Y
  nlinarith only [hΦ,hCost,hMon,hP]

#print axioms private_rounding_from_local_boundary_move
end
end MatroidBounds
