import Suite.RankV10OriginalThreeD
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000


/-- Actual image of a subspace under another subspace's orthogonal projection. -/
noncomputable def projectedGramSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (P S : Submodule ℂ E) : Submodule ℂ E :=
  S.map (P.subtype.comp P.orthogonalProjection.toLinearMap)

private theorem one_dimensional_span_coincidence_of_shared_nonzero
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (S T : Submodule ℂ E) (hS : Module.finrank ℂ S=1) (hT : Module.finrank ℂ T=1)
    (x : E) (hx : x≠0) (hxS : x∈S) (hxT : x∈T) : S=T := by
  let X := Submodule.span ℂ ({x}:Set E)
  have hxD : Module.finrank ℂ X=1 := finrank_span_singleton hx
  have hX (L : Submodule ℂ E) (hl : x ∈ L) (hL : Module.finrank ℂ L=1) : X=L := by
    have le : X≤L := Submodule.span_le.mpr (by simpa using hl)
    by_contra H
    have H' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le H)
    omega
  exact (hX S hxS hS).symm.trans (hX T hxT hT)

/-- A shared nonzero axis of two old Gram fibers is annihilated by
any third fiber whose two rank-one projected incidence lines are
distinct. Its normal line back in the first fiber therefore lies
in the shared axis's hyperplane. This is the actual geometric
input to the degree bound on off-line occupied directions. -/
theorem shared_axis_off_line_projects_into_hyperplane
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (I J K : Submodule ℂ E) (e : E) (hi : e∈I) (hj : e∈J)
    (rankI : Module.finrank ℂ (projectedGramSubspace K I)=1)
    (rankJ : Module.finrank ℂ (projectedGramSubspace K J)=1)
    (distinct : projectedGramSubspace K I≠projectedGramSubspace K J) :
    K.orthogonalProjection e=0 ∧
      projectedGramSubspace I K≤(Submodule.span ℂ ({e}:Set E))ᗮ := by
  have hz : K.orthogonalProjection e=0 := by
    by_contra H
    let x := K.orthogonalProjectionFn e
    have hx : x≠0 := fun hz => H (Subtype.ext hz)
    exact distinct (one_dimensional_span_coincidence_of_shared_nonzero _ _ rankI rankJ x hx
      ⟨e,hi,rfl⟩ ⟨e,hj,rfl⟩)
  have heK : e ∈ Kᗮ := Submodule.orthogonalProjection_eq_zero_iff.mp hz
  refine ⟨hz,?_⟩
  rintro z ⟨x,hx,rfl⟩
  rw [Submodule.mem_orthogonal]
  intro w hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  change ⟪c • e,I.orthogonalProjectionFn x⟫_ℂ=0
  rw [inner_smul_left]
  have h1 := (Submodule.mem_orthogonal I _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal x) e hi
  change ⟪e,x-I.orthogonalProjectionFn x⟫_ℂ=0 at h1
  rw [inner_sub_right,sub_eq_zero] at h1
  have h2 := (Submodule.mem_orthogonal K _).mp heK x hx
  have h3 : ⟪e,x⟫_ℂ=0 := by rw [←inner_conj_symm,h2,map_zero]
  rw [←h1,h3,mul_zero]

#print axioms shared_axis_off_line_projects_into_hyperplane

/-- Actual common axes make their first labels collinear: at a fixed
label, the projections of every other label sharing the axis are the
same rank-one subspace. The normal-curve direction implication can
therefore be applied to these actual projected images. -/
theorem common_gram_axis_label_vectors_are_collinear
    {A E I : Type*} [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (V : I → Submodule ℂ E) (x : I → A) (e : E) (he : e≠0)
    (i j : I) (hij : i≠j) (hi : e ∈ V i) (hj : e ∈ V j)
    (rankOne : ∀ k l, k≠l → e∈V k → e∈V l →
      Module.finrank ℂ (projectedGramSubspace (V k) (V l))=1)
    (direction : ∀ k l m, k≠l → k≠m →
      projectedGramSubspace (V k) (V l)=projectedGramSubspace (V k) (V m) →
      x m∈Submodule.span ℂ ({x k,x l}:Set A)) :
    ∀ k, e∈V k → x k∈Submodule.span ℂ ({x i,x j}:Set A) := by
  classical
  intro k hk
  by_cases Hi : k=i
  · subst k; exact Submodule.subset_span (by simp)
  by_cases Hj : k=j
  · subst k; exact Submodule.subset_span (by simp)
  have hp : (V i).orthogonalProjectionFn e=e :=
    Submodule.orthogonalProjection_eq_self_iff.mpr hi
  have hxj : e ∈ projectedGramSubspace (V i) (V j) := ⟨e,hj,hp⟩
  have hxk : e ∈ projectedGramSubspace (V i) (V k) := ⟨e,hk,hp⟩
  have heq := one_dimensional_span_coincidence_of_shared_nonzero
    (projectedGramSubspace (V i) (V j)) (projectedGramSubspace (V i) (V k))
    (rankOne i j hij hi hj) (rankOne i k (Ne.symm Hi) hi hk) e he hxj hxk
  exact direction i j k hij (Ne.symm Hi) heq

#print axioms common_gram_axis_label_vectors_are_collinear

end PPTRank
