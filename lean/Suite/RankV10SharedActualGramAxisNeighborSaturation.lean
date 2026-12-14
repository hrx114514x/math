import Suite.RankV10NeighborDirectionSaturation
import Suite.RankV10NormalCurveIncidence
import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace
open scoped BigOperators
/-- An incident unit edge makes all other occupied normal directions lie in
one hyperplane. Once this gives at most k of them, the actual angle sum,
line capacities and positive weights force every neighbor edge to be unit. -/
theorem unit_edge_neighbor_capacity_forces_total_saturation
    {G : Type*} [Fintype G] {J : G → Type*} [∀ i, Fintype (J i)]
    (k : ℕ) (m : ℝ) (hm0 : 0<m) (w a : ∀ g, J g → ℝ)
    (hw : ∀ g j, 0<w g j) (ha : ∀ g j, a g j≤1)
    (hm : ∀ g, (∑ j, w g j)≤m)
    (hsum : (∑ g, ∑ j, w g j*a g j)=(k+1:ℕ)*m)
    (g₀ : G) [DecidableEq G] (hUpper : (Finset.univ.erase g₀ : Finset G).card≤k) :
    Fintype.card G=k+1 ∧
      (∀ g, (∑ j,w g j)=m) ∧ (∀ g j, a g j=1) := by
  classical
  have hBound (g : G) : (∑ j, w g j*a g j)≤m := (Finset.sum_le_sum fun j _ =>
    (mul_le_mul_of_nonneg_left (ha g j) (hw g j).le).trans_eq (mul_one _)).trans (hm g)
  have hc := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => hBound g)
  rw [hsum] at hc
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hc
  have hReal := le_of_mul_le_mul_right hc hm0
  have hLower : k+1≤Fintype.card G := by exact_mod_cast hReal
  have heq : Fintype.card G=k+1 := by
    have H := Finset.card_erase_add_one (Finset.mem_univ g₀)
    rw [Finset.card_univ] at H
    omega
  exact ⟨heq,neighbor_direction_sum_saturation m w a hw ha hm
    (by simpa [heq] using hsum)⟩
#print axioms unit_edge_neighbor_capacity_forces_total_saturation
/-- Explicit normal-curve hyperplane intersection gives the actual
number of remaining neighbor directions, which saturates every edge. -/
theorem unit_edge_normal_curve_forces_total_neighbor_saturation
    {V G : Type*} [AddCommGroup V] [Module ℂ V] [Fintype G] [DecidableEq G]
    {J : G → Type*} [∀ i, Fintype (J i)] (k : ℕ)
    (m : ℝ) (hm0 : 0<m) (weights angles : ∀ g, J g → ℝ)
    (hw : ∀ g j, 0<weights g j) (ha : ∀ g j, angles g j≤1)
    (hm : ∀ g, (∑ j, weights g j)≤m)
    (hsum : (∑ g, ∑ j, weights g j*angles g j)=(k+1:ℕ)*m)
    (g₀ : G) (p : G → ℂ)
    (hp : Set.InjOn p {g | g≠g₀})
    (w : Fin (k+1) → V) (ℓ : V →ₗ[ℂ] ℂ)
    (hNonzero : ∃ i, ℓ (w i)≠0)
    (hplane : ∀ g, g≠g₀ → ℓ (normalCurve w (p g))=0) :
    Fintype.card G=k+1 ∧
      (∀ g, (∑ j,weights g j)=m) ∧ (∀ g j, angles g j=1) := by
  classical
  let X : Finset G := Finset.univ.erase g₀
  have hInj : Set.InjOn p (X:Set G) := by
    intro g hg h hh he
    exact hp (Finset.ne_of_mem_erase hg) (Finset.ne_of_mem_erase hh) he
  have H := actual_normal_curve_hyperplane_finite_intersection_bound w ℓ hNonzero
    (X.image p) (fun z hz => by
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
      exact hplane g (Finset.ne_of_mem_erase hg))
  rw [Finset.card_image_of_injOn hInj] at H
  exact unit_edge_neighbor_capacity_forces_total_saturation k m hm0 weights angles hw ha hm hsum g₀ H
#print axioms unit_edge_normal_curve_forces_total_neighbor_saturation
/-- The local propagation step with actual Gram projections: a common
nonzero axis of two fibers erases the off-line incidence, and the resulting
normal-curve hyperplane bound forces all actual neighbor weights to saturate. -/
theorem shared_actual_gram_axis_forces_neighbor_saturation
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype G] [DecidableEq G]
    {D : G → Type*} [∀ g, Fintype (D g)] {k : ℕ}
    (I J : Submodule ℂ E) (K : G → Submodule ℂ E)
    (axis : E) (h0 : axis≠0) (hi : axis∈I) (hj : axis∈J)
    (g₀ : G) (p : G → ℂ) (hp : Set.InjOn p {g | g≠g₀})
    (w : Basis (Fin (k+1)) ℂ I)
    (hCurve : ∀ g, g≠g₀ → ((normalCurve (fun i => w i) (p g):I):E) ∈ projectedGramSubspace I (K g))
    (hRankI : ∀ g, g≠g₀ → Module.finrank ℂ (projectedGramSubspace (K g) I)=1)
    (hRankJ : ∀ g, g≠g₀ → Module.finrank ℂ (projectedGramSubspace (K g) J)=1)
    (hDifferent : ∀ g, g≠g₀ → projectedGramSubspace (K g) I≠projectedGramSubspace (K g) J)
    (m : ℝ) (hm0 : 0<m) (weights angles : ∀ g, D g → ℝ)
    (hw : ∀ g d, 0<weights g d) (ha : ∀ g d, angles g d≤1)
    (hm : ∀ g, (∑ d,weights g d)≤m)
    (hsum : (∑ g, ∑ d,weights g d*angles g d)=(k+1:ℕ)*m) :
    Fintype.card G=k+1 ∧
      (∀ g, (∑ d,weights g d)=m) ∧ (∀ g d, angles g d=1) := by
  classical
  let L : I →ₗ[ℂ] ℂ := (innerSL ℂ axis).toLinearMap.comp I.subtype
  have hL : L ≠ 0 := by
    intro H
    have h := congrArg (fun f : I →ₗ[ℂ] ℂ => f ⟨axis,hi⟩) H
    change ⟪axis,axis⟫_ℂ=0 at h
    exact h0 (inner_self_eq_zero.mp h)
  have hW : ∃ r, L (w r)≠0 := by
    by_contra! H
    apply hL
    apply w.ext
    intro i
    exact H i
  have hPlane (g : G) (hg : g≠g₀) : L (normalCurve (fun i => w i) (p g))=0 := by
    have H := (shared_axis_off_line_projects_into_hyperplane I J (K g) axis hi hj
      (hRankI g hg) (hRankJ g hg) (hDifferent g hg)).2 (hCurve g hg)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp H
  exact unit_edge_normal_curve_forces_total_neighbor_saturation k m hm0
    weights angles hw ha hm hsum g₀ p hp _ L hW hPlane
#print axioms shared_actual_gram_axis_forces_neighbor_saturation
end PPTRank
