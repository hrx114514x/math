import Suite.FKSGroupCapacityFull
import Suite.FKSGroupCapacityExtremeHull
import Suite.FKSGroupCapacityScore

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def adjustedCapacityPrice (ed : E→Finset V) (h : E→ℝ) : (E→ℝ) →L[ℝ] ℝ :=
  ∑ e : E,(h e*discount (ed e).card) • ContinuousLinearMap.proj e

theorem adjustedCapacityPrice_eval (ed : E→Finset V) (h x : E→ℝ) :
    adjustedCapacityPrice ed h x = ∑ e,h e*(discount (ed e).card*x e) := by
  simp [adjustedCapacityPrice,ContinuousLinearMap.sum_apply,mul_assoc]

theorem capacity_law_price_upper_bound (ed : E→Finset V) (b : V→ℕ) (h : E→ℝ)
    (M : ℝ) (p : Finset E→ℝ) (hp : CapacityLaw ed b p)
    (ht : ∀ m,CapacityMatching ed b m→capacityPrice h m≤M) :
    (∑ e,h e*marginal p e)≤M := by
  have H : (∑ m,p m*capacityPrice h m)≤∑ m,p m*M := by
    apply Finset.sum_le_sum
    intro m _
    by_cases H₀ : p m=0
    · simp [H₀]
    · have Hpos : 0<p m := lt_of_le_of_ne (hp.1 m) (Ne.symm H₀)
      exact mul_le_mul_of_nonneg_left (ht m (hp.2.2 m Hpos)) (hp.1 m)
  rwa [capacity_price_expectation,← Finset.sum_mul,hp.2.1,one_mul] at H

theorem adjustedCapacityPrice_bound (ed : E→Finset V) (b : V→ℕ) (h : E→ℝ)
    (M : ℝ) (he : ∀ e,(ed e).Nonempty)
    (ht : ∀ m,CapacityMatching ed b m→capacityPrice h m≤M)
    (x : E→ℝ) (hx : x∈capacitySet ed b) : adjustedCapacityPrice ed h x≤M := by
  obtain ⟨p,hp,hm⟩ := general_integer_capacity_FKS ed b x he hx
  rw [adjustedCapacityPrice_eval]
  simpa only [hm] using capacity_law_price_upper_bound ed b h M p hp ht

def optimalCapacityFace (ed : E→Finset V) (b : V→ℕ) (h : E→ℝ) (M : ℝ) : Set (E→ℝ) :=
  capacitySet ed b ∩ adjustedCapacityPrice ed h ⁻¹' {M}

theorem optimalCapacityFace_extreme (ed : E→Finset V) (b : V→ℕ) (h : E→ℝ) (M : ℝ)
    (he : ∀ e,(ed e).Nonempty)
    (ht : ∀ m,CapacityMatching ed b m→capacityPrice h m≤M)
    (hne : (optimalCapacityFace ed b h M).Nonempty) :
    IsExtreme ℝ (capacitySet ed b) (optimalCapacityFace ed b h M) := by
  let L := adjustedCapacityPrice ed h
  have hB := adjustedCapacityPrice_bound ed b h M he ht
  have heq : optimalCapacityFace ed b h M = {y∈capacitySet ed b | ∀ z∈capacitySet ed b,L z≤L y} := by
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
  have H : IsExposed ℝ (capacitySet ed b) (optimalCapacityFace ed b h M) := fun _ => ⟨L,heq⟩
  exact H.isExtreme

theorem optimalCapacityFace_from_basic (ed : E→Finset V) (b : V→ℕ) (h : E→ℝ) (M : ℝ)
    {T : Set (E→ℝ)} (hc : IsClosed T) (hv : Convex ℝ T)
    (ht : (optimalCapacityFace ed b h M).extremePoints ℝ ⊆ T) :
    optimalCapacityFace ed b h M ⊆ T := by
  have hcompact : IsCompact (optimalCapacityFace ed b h M) :=
    (capacitySet_compact ed b).inter_right (isClosed_singleton.preimage (adjustedCapacityPrice ed h).continuous)
  have hconvex : Convex ℝ (optimalCapacityFace ed b h M) :=
    (capacitySet_convex ed b).inter ((convex_singleton M).linear_preimage (adjustedCapacityPrice ed h).toLinearMap)
  have H := closure_minimal (convexHull_min ht hv) hc
  rwa [closure_convexHull_extremePoints hcompact hconvex] at H

/-- Any positive coordinate in a price-supported fractional point
already appears in a basic point with the same supporting price. -/
theorem optimalCapacityFace_basic_with_edge (ed : E→Finset V) (b : V→ℕ) (h : E→ℝ) (M : ℝ)
    (he : ∀ e,(ed e).Nonempty)
    (ht : ∀ m,CapacityMatching ed b m→capacityPrice h m≤M)
    (x : E→ℝ) (hx : x∈optimalCapacityFace ed b h M) (e : E) (hxe : 0<x e) :
    ∃ z,z∈(capacitySet ed b).extremePoints ℝ ∧ adjustedCapacityPrice ed h z=M ∧ 0<z e := by
  classical
  by_contra! H
  let L : (E→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e
  let T : Set (E→ℝ) := L ⁻¹' Set.Iic 0
  have hC : IsClosed T := isClosed_Iic.preimage L.continuous
  have hV : Convex ℝ T := (convex_Iic _).linear_preimage L.toLinearMap
  have hxB : (optimalCapacityFace ed b h M).extremePoints ℝ ⊆ T := fun z hz =>
    H z ((optimalCapacityFace_extreme ed b h M he ht ⟨x,hx⟩).extremePoints_subset_extremePoints hz) hz.1.2
  have h0 := optimalCapacityFace_from_basic ed b h M hC hV hxB hx
  exact (not_le_of_gt hxe) h0

#print axioms optimalCapacityFace_extreme
#print axioms optimalCapacityFace_basic_with_edge
end
end FKS
