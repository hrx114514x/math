import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2300000
/-- Actual endpoint subspace groups: the span of incidences with one
endpoint inherits the established orthogonality between distinct endpoint labels. -/
theorem endpoint_incidence_spans_are_orthogonal
    {E K Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : K → E) (q : K → Q)
    (h : ∀ i j, q i≠q j → ⟪a i,a j⟫_ℂ=0)
    (p r : Q) (hp : p≠r) :
    let A (p : Q) := Submodule.span ℂ (a '' {i | q i=p})
    ∀ x∈A p, ∀ y∈A r, ⟪x,y⟫_ℂ=0 := by
  dsimp only
  let X := Submodule.span ℂ (a '' {i | q i=p})
  let Y := Submodule.span ℂ (a '' {i | q i=r})
  have hYZ : Y≤Xᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have hL : X≤(ℂ ∙ a j)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [←inner_conj_symm,h i j (fun H => hp (hi.symm.trans (H.trans hj))),map_zero]
    exact (Submodule.mem_orthogonal' _ _).mpr fun x hx =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hL hx)
  exact fun x hx y hy => (Submodule.mem_orthogonal _ _).mp (hYZ hy) x hx
#print axioms endpoint_incidence_spans_are_orthogonal

/-- The reverse projection of a literal unit incidence onto the old
normal space is nonzero whenever the corresponding cross projection
is nonzero. -/
theorem reverse_projection_nonzero_of_actual_normal_incidence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (U K : Submodule ℂ E) (a : E) (ha : a∈K) (hUnit : ⟪a,a⟫_ℂ=1)
    (hCross : ∃ x∈U, ∃ t : ℂ, t≠0 ∧ (K.orthogonalProjection x:E)=t • a) :
    U.orthogonalProjection a≠0 := by
  obtain ⟨x,hx,t,ht,hEq⟩ := hCross
  intro H
  have Ho : a∈Uᗮ := Submodule.orthogonalProjection_eq_zero_iff.mp H
  have hxy := (Submodule.mem_orthogonal' _ _).mp Ho x hx
  have G := (Submodule.mem_orthogonal K _).mp (K.sub_orthogonalProjection_mem_orthogonal x) a ha
  change ⟪a,x-(K.orthogonalProjection x:E)⟫_ℂ=0 at G
  rw [inner_sub_right,sub_eq_zero,hxy,hEq,inner_smul_right,hUnit,mul_one] at G
  exact ht G.symm
#print axioms reverse_projection_nonzero_of_actual_normal_incidence
end PPTRank
