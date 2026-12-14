import Suite.RankV10FullPositiveImageTraceAttainers
import Mathlib.Analysis.InnerProductSpace.Projection
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 3400000
/-- The trace bound for one actual unit vector in a finite group. -/
theorem actual_unit_image_square_le_basis_trace
    {E F I : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →L[ℂ] F) (b : OrthonormalBasis I ℂ E) (x : E) (hX : ‖x‖=1) :
    ‖A x‖^2≤∑ i, ‖A (b i)‖^2 := by
  classical
  have hON : Orthonormal ℂ ((↑) : ({x}:Set E) → E) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i:E)=x := Set.mem_singleton_iff.mp i.2
    have hj : (j:E)=x := Set.mem_singleton_iff.mp j.2
    have he : i=j := Subtype.ext (hi.trans hj.symm)
    rw [hi,hj,if_pos he,inner_self_eq_norm_sq_to_K,hX]
    norm_num
  obtain ⟨S,d,hS,hd⟩ := hON.exists_orthonormalBasis_extension
  let i₀ : S := ⟨x,hS (by simp)⟩
  have he : d i₀=x := congrFun hd i₀
  rw [←actual_operator_basis_square_sum_independent A d b,←he]
  exact Finset.single_le_sum (f:=fun j => ‖A (d j)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)

/-- Bessel gives the full group trace budget for pairwise orthogonal
actual endpoint groups, on any fixed old normal subspace. -/
theorem orthogonal_endpoint_groups_total_projection_trace_le_finrank
    {E Q : Type*} [Fintype Q] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A : Q → Submodule ℂ E) (U : Submodule ℂ E)
    (ortho : ∀ i j, i≠j → ∀ x∈A i, ∀ y∈A j, ⟪x,y⟫_ℂ=0)
    (b : ∀ q, OrthonormalBasis (Fin (Module.finrank ℂ (A q))) ℂ (A q)) :
    (∑ q, ∑ i, ‖U.orthogonalProjection (b q i:E)‖^2)≤(Module.finrank ℂ U:ℝ) := by
  classical
  let J := Σ q, Fin (Module.finrank ℂ (A q))
  let a (i : J) := (b i.1 i.2:E)
  have hON : Orthonormal ℂ a := by
    rw [orthonormal_iff_ite]
    rintro ⟨p,i⟩ ⟨q,j⟩
    by_cases h : p=q
    · subst q
      have H := orthonormal_iff_ite.mp (b p).orthonormal i j
      by_cases h' : i=j
      · subst j
        simpa [a] using H
      · have hd : (⟨p,i⟩ : J)≠⟨p,j⟩ := fun H => h' (eq_of_heq (Sigma.mk.inj_iff.mp H).2)
        rw [if_neg hd]
        change ⟪b p i,b p j⟫_ℂ=0
        exact H.trans (if_neg h')
    · have hd : (⟨p,i⟩ : J)≠⟨q,j⟩ := fun H => h (congrArg Sigma.fst H)
      simpa [hd,a] using ortho p q h _ (b p i).2 _ (b q j).2
  let d := stdOrthonormalBasis ℂ U
  have hp (q : Q) (i : Fin (Module.finrank ℂ (A q))) :
      ‖U.orthogonalProjection (b q i:E)‖^2 =
        ∑ j, ‖⟪(b q i:E),(d j:E)⟫_ℂ‖^2 := by
    rw [←d.sum_sq_norm_inner]
    apply Finset.sum_congr rfl
    intro j _
    have H := (Submodule.mem_orthogonal U _).mp
      (U.sub_orthogonalProjection_mem_orthogonal (b q i:E)) (d j:E) (d j).2
    change ⟪(d j:E),(b q i:E)-(U.orthogonalProjection (b q i:E):E)⟫_ℂ=0 at H
    rw [inner_sub_right,sub_eq_zero] at H
    change ‖⟪(d j:E),(U.orthogonalProjection (b q i:E):E)⟫_ℂ‖^2=_
    rw [←H,norm_inner_symm]
  change (∑ q,∑ i,‖U.orthogonalProjection (b q i:E)‖^2)≤_
  simp_rw [hp]
  rw [←Fintype.sum_sigma (fun z : J => ∑ j, ‖⟪a z,(d j:E)⟫_ℂ‖^2),Finset.sum_comm]
  calc
    _ ≤ ∑ j, ‖(d j:E)‖^2 := Finset.sum_le_sum (fun j _ => hON.sum_inner_products_le (s:=Finset.univ) (d j:E))
    _ = _ := by simp [show ∀ j, ‖(d j:E)‖=1 from d.orthonormal.norm_eq_one]
#print axioms actual_unit_image_square_le_basis_trace
#print axioms orthogonal_endpoint_groups_total_projection_trace_le_finrank
end PPTRank
