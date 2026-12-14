import Suite.MatroidTightExceptionBudget
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {D V : Type} [Fintype V] [DecidableEq V] [DecidableEq D]

/-- The private-slot rounding conflict graph has degree at most
2C/epsilon² for disjoint directions supported on at most two variables. -/
theorem private_direction_conflict_degree
    (U : Finset D) (supp : D → Finset V)
    (hSize : ∀ a∈U,(supp a).card≤2)
    (hDis : Set.PairwiseDisjoint (↑U : Set D) supp)
    (m : V → V → ℝ) (ε C : ℝ) (hε : 0<ε) (hC : 0≤C)
    (hSquares : ∀ v,(∑ u : V,(m v u)^2)≤C) :
    ∀ a∈U, ((U.filter (fun b => b≠a ∧ ∃ v∈supp a,∃ u∈supp b,ε<m v u)).card:ℝ)≤
      2*C/ε^2 := by
  classical
  intro a ha
  let N := U.filter (fun b => b≠a ∧ ∃ v∈supp a,∃ u∈supp b,ε<m v u)
  let heavy (v : V) := (Finset.univ : Finset V).filter (fun u => ε < m v u)
  let H := (supp a).biUnion heavy
  have hHeavy (v : V) : ((heavy v).card:ℝ)≤C/ε^2 := by
    apply (le_div_iff₀ (show 0<ε^2 by positivity)).mpr
    calc
      _ = ∑ u ∈ heavy v, ε^2 := by simp
      _ ≤ ∑ u ∈ heavy v, (m v u)^2 := by
        apply Finset.sum_le_sum
        intro u hu
        have hh := (Finset.mem_filter.mp hu).2
        have hu0 : 0≤m v u := hε.le.trans hh.le
        exact pow_le_pow_left₀ hε.le hh.le 2
      _ ≤ ∑ u : V,(m v u)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ C := hSquares v
  have hGet (b : D) (hb : b∈N) : ∃ u∈supp b,u∈H := by
    obtain ⟨v,hv,u,hu,hq⟩ := (Finset.mem_filter.mp hb).2.2
    exact ⟨u,hu,Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩⟩
  let pick (b : D) (hb : b∈N) := Classical.choose (hGet b hb)
  let p (b : D) : Option V := if hb : b∈N then some (pick b hb) else none
  have hCard' : N.card≤(H.image some).card := by
    apply Finset.card_le_card_of_injOn p
    · intro b hb
      rw [show p b=some (pick b hb) by simp only [p,dif_pos hb]]
      exact Finset.mem_image_of_mem some (Classical.choose_spec (hGet b hb)).2
    · intro b hb c hc hbc
      change b∈N at hb
      change c∈N at hc
      have he : pick b hb=pick c hc := by simpa only [p,dif_pos hb,dif_pos hc,Option.some.injEq] using hbc
      apply Classical.byContradiction
      intro hne
      have h := hDis (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hne
      have hbP : pick b hb∈supp b := (Classical.choose_spec (hGet b hb)).1
      have hcP : pick c hc∈supp c := (Classical.choose_spec (hGet c hc)).1
      exact (Finset.disjoint_left.mp h) hbP (he.symm ▸ hcP)
  rw [Finset.card_image_of_injective H (Option.some_injective V)] at hCard'
  have hCard : (N.card:ℝ)≤H.card := by exact_mod_cast hCard'
  have hB := rank_load_biUnion_le (fun _ : V => (1:ℝ)) (fun _ => zero_le_one) (supp a) heavy
  have hH : (H.card:ℝ)≤∑ v ∈ supp a,((heavy v).card:ℝ) := by
    simpa [rankLoad,H] using hB
  change (N.card:ℝ)≤2*C/ε^2
  have hSupp : ((supp a).card:ℝ)≤2 := by exact_mod_cast hSize a ha
  calc
    _ ≤ ∑ v ∈ supp a,((heavy v).card:ℝ) := hCard.trans hH
    _ ≤ ∑ _v ∈ supp a,C/ε^2 := Finset.sum_le_sum (fun v _ => hHeavy v)
    _ = ((supp a).card:ℝ)*(C/ε^2) := by simp
    _ ≤ 2*C/ε^2 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSupp hC) (sq_nonneg ε)

#print axioms private_direction_conflict_degree
end
end MatroidBounds
