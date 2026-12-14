import Suite.FKSCriticalSetup

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

theorem frac_exists_extreme_large_sum (edge : E → Finset V)
    (hn : ∀ e, (edge e).Nonempty) (K : ℝ)
    (hf : ∃ x ∈ FKS.fracSet edge, K < ∑ e : E, x e) :
    ∃ x ∈ (FKS.fracSet edge).extremePoints ℝ, K < ∑ e : E, x e := by
  classical
  by_contra! h
  obtain ⟨x,hx,hbig⟩ := hf
  let G : (E → ℝ) →L[ℝ] ℝ :=
    ∑ e : E, ContinuousLinearMap.proj (R := ℝ) e
  have hG (x : E → ℝ) : G x = ∑ e : E, x e := by
    simp [G,ContinuousLinearMap.sum_apply]
  let s : Set (E → ℝ) := G ⁻¹' Set.Iic K
  have hs : IsClosed s := isClosed_Iic.preimage G.continuous
  have hc : Convex ℝ s := (convex_Iic K).linear_preimage G.toLinearMap
  have hin : (FKS.fracSet edge).extremePoints ℝ ⊆ s := by
    intro y hy
    change G y ≤ K
    rw [hG]
    exact h y hy
  have hh : closure (convexHull ℝ ((FKS.fracSet edge).extremePoints ℝ)) ⊆ s :=
    closure_minimal (convexHull_min hin hc) hs
  rw [closure_convexHull_extremePoints (FKS.fracSet_compact edge hn) (FKS.fracSet_convex edge)] at hh
  have hx' := hh hx
  change G x ≤ K at hx'
  rw [hG] at hx'
  exact (not_lt_of_ge hx') hbig

/-- Dropping zero coordinates of a feasible extreme vector preserves its
    extremality and objective. The support is the actual positive support
    and the transport back is extension by zero. -/
theorem restrict_extreme_to_positive_support (edge : E → Finset V) (x : E → ℝ)
    (hx : x ∈ (FKS.fracSet edge).extremePoints ℝ) :
    let X := {e : E // 0 < x e}
    let y : X → ℝ := fun e => x e.val
    let ed : X → Finset V := fun e => edge e.val
    y ∈ (FKS.fracSet ed).extremePoints ℝ ∧
      (∑ e : X, y e) = ∑ e : E, x e := by
  classical
  let X := {e : E // 0 < x e}
  let y : X → ℝ := fun e => x e.val
  let ed : X → Finset V := fun e => edge e.val
  let L (f : X → ℝ) (e : E) := if h : 0 < x e then f ⟨e,h⟩ else 0
  have hL (f : X → ℝ) (v : V) :
      (∑ e ∈ Finset.univ.filter (fun e => v ∈ edge e), L f e) =
      ∑ e ∈ Finset.univ.filter (fun e : X => v ∈ ed e), f e := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ e : X, (if v ∈ edge e.val then L f e.val else 0) := by
        rw [← Finset.subtype_univ (fun e : E => 0 < x e), Finset.sum_subtype_eq_sum_filter (fun a : E => if v ∈ edge a then L f a else 0)]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : 0 < x e <;> simp [he,L]
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        simp [L,e.property,ed]
  have hLy : L y = x := by
    funext e
    by_cases h : 0 < x e
    · simp [L,h,y]
    · have hzero : x e = 0 := le_antisymm (le_of_not_gt h) (hx.1.1 e)
      simp [L,h,hzero]
  have hfeas (f : X → ℝ) (hf : f ∈ FKS.fracSet ed) : L f ∈ FKS.fracSet edge := by
    constructor
    · intro e
      by_cases he : 0 < x e
      · simpa [L,he] using hf.1 ⟨e,he⟩
      · simp [L,he]
    · intro v
      rw [hL]
      exact hf.2 v
  refine ⟨⟨⟨fun e => e.property.le,fun v => ?_⟩,?_⟩,?_⟩
  · rw [← hL y, hLy]
    exact hx.1.2 v
  · intro f hf g hg h
    obtain ⟨a,b,ha,hb,hab,hh⟩ := h
    have hOrig : x ∈ openSegment ℝ (L f) (L g) := by
      refine ⟨a,b,ha,hb,hab,?_⟩
      funext e
      have eh := congrFun hh
      by_cases he : 0 < x e
      · simpa [L,he,Pi.smul_apply,smul_eq_mul,y] using eh ⟨e,he⟩
      · have hz : x e = 0 := le_antisymm (le_of_not_gt he) (hx.1.1 e)
        simp [L,he,hz]
    have hhf := hx.2 (hfeas f hf) (hfeas g hg) hOrig
    constructor
    · funext e
      simpa [L,e.property,y] using congrFun hhf.1 e.val
    · funext e
      simpa [L,e.property,y] using congrFun hhf.2 e.val
  · calc
      (∑ e : X, y e) = ∑ e : X, L y e.val := by simp [hLy,y]
      _ = ∑ e : E, L y e := by
        rw [← Finset.subtype_univ (fun e : E => 0 < x e), Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : 0 < x e <;> simp [L,he]
      _ = _ := by rw [hLy]

#print axioms frac_exists_extreme_large_sum
#print axioms restrict_extreme_to_positive_support
end
end MatroidBounds
