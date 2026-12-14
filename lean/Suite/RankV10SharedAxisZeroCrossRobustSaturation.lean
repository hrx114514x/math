import Suite.RankV10SharedActualGramAxisNeighborSaturation

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2600000

/-- Off a shared axis's projective line there is no projection of that
axis to a third normal space, including when either cross projection
is identically zero. -/
theorem shared_axis_off_projective_line_even_with_zero_cross_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (I J K : Submodule ℂ E) (e : E) (hi : e∈I) (hj : e∈J)
    (rankI : Module.finrank ℂ (projectedGramSubspace K I)≤1)
    (rankJ : Module.finrank ℂ (projectedGramSubspace K J)≤1)
    (distinct : Module.finrank ℂ (projectedGramSubspace K I)=1 →
      Module.finrank ℂ (projectedGramSubspace K J)=1 →
      projectedGramSubspace K I≠projectedGramSubspace K J) :
    K.orthogonalProjection e=0 ∧
      projectedGramSubspace I K≤(Submodule.span ℂ ({e}:Set E))ᗮ := by
  have hz : K.orthogonalProjection e=0 := by
    by_cases h : K.orthogonalProjection e=0
    · exact h
    exfalso
    let x := K.orthogonalProjectionFn e
    have hx : x≠0 := fun hz => h (Subtype.ext hz)
    have lower (S : Submodule ℂ E) (he : e∈S) :
        1≤Module.finrank ℂ (projectedGramSubspace K S) := by
      have H : Submodule.span ℂ {x} ≤ projectedGramSubspace K S :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨e,he,rfl⟩
      simpa [finrank_span_singleton hx] using Submodule.finrank_mono H
    have hI := le_antisymm rankI (lower I hi)
    have hJ := le_antisymm rankJ (lower J hj)
    exact h (shared_axis_off_line_projects_into_hyperplane I J K e hi hj hI hJ (distinct hI hJ)).1
  have heK : e ∈ Kᗮ := Submodule.orthogonalProjection_eq_zero_iff.mp hz
  refine ⟨hz,?_⟩
  rintro z ⟨x,hx,rfl⟩
  rw [Submodule.mem_orthogonal]
  intro a ha
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
  change ⟪c • e,I.orthogonalProjectionFn x⟫_ℂ=0
  rw [inner_smul_left]
  have h1 := (Submodule.mem_orthogonal I _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal x) e hi
  change ⟪e,x-I.orthogonalProjectionFn x⟫_ℂ=0 at h1
  rw [inner_sub_right,sub_eq_zero] at h1
  have h2 := (Submodule.mem_orthogonal K _).mp heK x hx
  rw [←h1,←inner_conj_symm,h2,map_zero,mul_zero]
#print axioms shared_axis_off_projective_line_even_with_zero_cross_projection

/-- The local propagation step with actual Gram projections: a common
nonzero axis of two fibers erases the off-line incidence, and the resulting
normal-curve hyperplane bound forces all actual neighbor weights to saturate. -/
theorem shared_actual_gram_axis_forces_neighbor_saturation_with_zero_cross
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype G] [DecidableEq G]
    {D : G → Type*} [∀ g, Fintype (D g)] {k : ℕ}
    (I J : Submodule ℂ E) (K : G → Submodule ℂ E)
    (axis : E) (h0 : axis≠0) (hi : axis∈I) (hj : axis∈J)
    (g₀ : G) (p : G → ℂ) (hp : Set.InjOn p {g | g≠g₀})
    (w : Basis (Fin (k+1)) ℂ I)
    (hCurve : ∀ g, g≠g₀ → ((normalCurve (fun i => w i) (p g):I):E) ∈ projectedGramSubspace I (K g))
    (hRankI : ∀ g, g≠g₀ → Module.finrank ℂ (projectedGramSubspace (K g) I)≤1)
    (hRankJ : ∀ g, g≠g₀ → Module.finrank ℂ (projectedGramSubspace (K g) J)≤1)
    (hDifferent : ∀ g, g≠g₀ → Module.finrank ℂ (projectedGramSubspace (K g) I)=1 →
      Module.finrank ℂ (projectedGramSubspace (K g) J)=1 → projectedGramSubspace (K g) I≠projectedGramSubspace (K g) J)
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
    have H := (shared_axis_off_projective_line_even_with_zero_cross_projection I J (K g) axis hi hj
      (hRankI g hg) (hRankJ g hg) (hDifferent g hg)).2 (hCurve g hg)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp H
  exact unit_edge_normal_curve_forces_total_neighbor_saturation k m hm0
    weights angles hw ha hm hsum g₀ p hp _ L hW hPlane
#print axioms shared_actual_gram_axis_forces_neighbor_saturation_with_zero_cross

end PPTRank
