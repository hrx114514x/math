import Suite.FKSRetainBudgetComplete
import Suite.MatroidV10RyserSupport

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def adjustedPrice (ed : E → Finset V) (w : E → ℝ) : (E → ℝ) →L[ℝ] ℝ :=
  ∑ e : E, (w e * discount (ed e).card) • ContinuousLinearMap.proj e

theorem adjustedPrice_eval (ed : E → Finset V) (w x : E → ℝ) :
    adjustedPrice ed w x = objective w (edgeMass ed x) := by
  simp [adjustedPrice,ContinuousLinearMap.sum_apply,objective,edgeMass,mul_assoc]

theorem law_score_upper_bound (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (p : Finset E → ℝ) (hp : Law ed p) (ht : ∀ m, Matching ed m → matchingScore w m ≤ M) :
    objective w (marginal p) ≤ M := by
  rw [← mean_matchingScore]
  have H (s : Finset E) : p s * matchingScore w s ≤ p s * M := by
    by_cases h : p s=0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (ht _ (hp.2.2 _ (lt_of_le_of_ne (hp.1 s) (Ne.symm h)))) (hp.1 s)
  simpa only [← Finset.sum_mul,hp.2.1,one_mul] using
    (Finset.sum_le_sum (s:=(Finset.univ : Finset (Finset E))) (fun s _ => H s))

theorem law_score_equal_on_support (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (p : Finset E → ℝ) (hp : Law ed p) (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (h : objective w (marginal p)=M) (s : Finset E) (hs : 0 < p s) : matchingScore w s=M := by
  classical
  have H (s : Finset E) : p s * matchingScore w s ≤ p s * M := by
    by_cases h : p s=0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (ht _ (hp.2.2 _ (lt_of_le_of_ne (hp.1 s) (Ne.symm h)))) (hp.1 s)
  apply le_antisymm (ht _ (hp.2.2 _ hs))
  by_contra! hS
  have H' := Finset.sum_lt_sum (s:=(Finset.univ : Finset (Finset E))) (fun m _ => H m)
    ⟨s,Finset.mem_univ _,mul_lt_mul_of_pos_left hS hs⟩
  rw [mean_matchingScore,h,← Finset.sum_mul,hp.2.1,one_mul] at H'
  exact (lt_irrefl _) H'

theorem adjustedPrice_upper_bound (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (he : ∀ e, (ed e).Nonempty) (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (x : E → ℝ) (hx : Feasible ed x) : adjustedPrice ed w x ≤ M := by
  obtain ⟨p,hp,hy⟩ := general_nonuniform_FKS ed he x hx
  rw [adjustedPrice_eval,← show marginal p=edgeMass ed x from funext hy]
  exact law_score_upper_bound ed w M p hp ht

def optimalFracFace (ed : E → Finset V) (w : E → ℝ) (M : ℝ) : Set (E → ℝ) :=
  fracSet ed ∩ (adjustedPrice ed w) ⁻¹' {M}

theorem optimalFracFace_compact (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (he : ∀ e, (ed e).Nonempty) : IsCompact (optimalFracFace ed w M) :=
  (fracSet_compact ed he).inter_right (isClosed_singleton.preimage (adjustedPrice ed w).continuous)

theorem optimalFracFace_convex (ed : E → Finset V) (w : E → ℝ) (M : ℝ) :
    Convex ℝ (optimalFracFace ed w M) :=
  (fracSet_convex ed).inter ((convex_singleton M).linear_preimage (adjustedPrice ed w).toLinearMap)

theorem optimalFracFace_extreme (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (he : ∀ e, (ed e).Nonempty) (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hne : (optimalFracFace ed w M).Nonempty) :
    IsExtreme ℝ (fracSet ed) (optimalFracFace ed w M) := by
  let L := adjustedPrice ed w
  have hB := adjustedPrice_upper_bound ed w M he ht
  have heq : optimalFracFace ed w M = {y ∈ fracSet ed | ∀ z ∈ fracSet ed, L z ≤ L y} := by
    obtain ⟨x,hx,hval⟩ := hne
    change L x=M at hval
    ext y
    constructor
    · rintro ⟨hy,heq⟩
      change L y=M at heq
      exact ⟨hy,fun z hz => heq ▸ hB z hz⟩
    · rintro ⟨hy,hmax⟩
      refine ⟨hy,?_⟩
      change L y=M
      exact le_antisymm (hB y hy) (hval ▸ (hmax x hx))
  have HH : IsExposed ℝ (fracSet ed) (optimalFracFace ed w M) :=
    fun _ => ⟨L,heq⟩
  exact HH.isExtreme

/-- A closed convex predicate that holds on every basic optimum holds
    throughout the actual optimizing fractional face. -/
theorem optimalFracFace_from_basic (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (he : ∀ e, (ed e).Nonempty) {target : Set (E → ℝ)}
    (hC : IsClosed target) (hV : Convex ℝ target)
    (hx : ∀ x ∈ (optimalFracFace ed w M).extremePoints ℝ, x ∈ target) :
    optimalFracFace ed w M ⊆ target := by
  have h := closure_minimal (convexHull_min hx hV) hC
  rwa [closure_convexHull_extremePoints (optimalFracFace_compact ed w M he)
    (optimalFracFace_convex ed w M)] at h

/-- Every positive label in an optimizer occurs in some actual extreme
    optimum, with the same global exposed price. -/
theorem optimalFracFace_basic_with_edge (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (he : ∀ e, (ed e).Nonempty) (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (x : E → ℝ) (hx : x ∈ optimalFracFace ed w M) (e : E) (hxe : 0 < x e) :
    ∃ z, z ∈ (fracSet ed).extremePoints ℝ ∧ adjustedPrice ed w z=M ∧ 0 < z e := by
  classical
  by_contra! H
  let L : (E → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e
  let T : Set (E → ℝ) := L ⁻¹' Set.Iic 0
  have hC : IsClosed T := isClosed_Iic.preimage L.continuous
  have hV : Convex ℝ T := (convex_Iic _).linear_preimage L.toLinearMap
  have hxB (z : E → ℝ) (hz : z ∈ (optimalFracFace ed w M).extremePoints ℝ) : z ∈ T :=
    H z ((optimalFracFace_extreme ed w M he ht ⟨x,hx⟩).extremePoints_subset_extremePoints hz) hz.1.2
  have h0 := optimalFracFace_from_basic ed w M he hC hV hxB hx
  exact (not_le_of_gt hxe) h0

#print axioms law_score_equal_on_support
#print axioms optimalFracFace_extreme
#print axioms optimalFracFace_basic_with_edge
end
end FKS
