import Suite.RankV10ProductZeroDifferential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

open scoped InnerProductSpace Topology
namespace PPTRank
set_option maxHeartbeats 2300000

/-- A rank m slice of the image of a linear map admits a projection to
m coordinates whose composite is still onto. -/
theorem linear_projection_surjective_on_rank_subspace
    {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (D : V →ₗ[ℂ] E) (m : ℕ)
    (hr : m ≤ Module.finrank ℂ (LinearMap.range D)) :
    ∃ Q : E →ₗ[ℂ] (Fin m → ℂ), Function.Surjective (Q.comp D) := by
  let R := LinearMap.range D
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := R) hr
  let J : (Fin m → ℂ) →ₗ[ℂ] E := R.subtype.comp (Fintype.linearCombination ℂ v)
  have hJ : Function.Injective J := Subtype.val_injective.comp hv.fintypeLinearCombination_injective
  obtain ⟨Q,hQ⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  refine ⟨Q,fun w => ?_⟩
  obtain ⟨u,hu⟩ := (Fintype.linearCombination ℂ v w).2
  refine ⟨u,?_⟩
  change Q (D u) = w
  rw [hu]
  exact DFunLike.congr_fun hQ w

/-- Higher derivative rank is open for the actual bilinear Gram family.
This allows a nearby point avoiding old normal families to remain
regular in the particular projected dimension. -/
theorem higher_rank_gram_differential_is_open
    {A B E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (m : ℕ) :
    IsOpen {p : A × B | m ≤ Module.finrank ℂ (LinearMap.range
      (productBilinearDifferential C p.1 p.2))} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let D (q : A × B) := productBilinearDifferential C q.1 q.2
  let F := Fin m → ℂ
  obtain ⟨Q,hQ⟩ := linear_projection_surjective_on_rank_subspace (D p) m hp
  obtain ⟨S,hS⟩ := (Q.comp (D p)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hQ)
  let M : A × B →ₗ[ℂ] F →L[ℂ] F := {
    toFun := fun q => LinearMap.toContinuousLinearMap ((Q.comp (D q)).comp S)
    map_add' q r := by
      apply ContinuousLinearMap.ext
      intro z
      change Q (C (S z).1 (q.2+r.2)+C (q.1+r.1) (S z).2) =
        Q (C (S z).1 q.2+C q.1 (S z).2) + Q (C (S z).1 r.2+C r.1 (S z).2)
      simp only [map_add,LinearMap.add_apply]
      abel
    map_smul' a q := by
      apply ContinuousLinearMap.ext
      intro z
      change Q (C (S z).1 (a • q.2)+C (a • q.1) (S z).2) =
        a • Q (C (S z).1 q.2+C q.1 (S z).2)
      simp only [map_smul,LinearMap.smul_apply]
      rw [← smul_add,map_smul]
  }
  have hdet : Continuous (fun q => (M q).det) :=
    ContinuousLinearMap.continuous_det.comp M.continuous_of_finiteDimensional
  have hdetp : (M p).det ≠ 0 := by
    change LinearMap.det ((Q.comp (D p)).comp S) ≠ 0
    rw [hS,LinearMap.det_id]
    exact one_ne_zero
  have hU : {q | (M q).det ≠ 0} ∈ 𝓝 p :=
    (isOpen_ne.preimage hdet).mem_nhds hdetp
  apply Filter.mem_of_superset hU
  intro q hq
  let N := (Q.comp (D q)).comp S
  have hn : LinearMap.det N ≠ 0 := hq
  have hs : Function.Surjective N := (LinearMap.equivOfDetNeZero N hn).surjective
  let T := Q.comp (LinearMap.range (D q)).subtype
  have ht : Function.Surjective T := by
    intro z
    obtain ⟨v,hv⟩ := hs z
    exact ⟨⟨D q (S v),⟨S v,rfl⟩⟩,hv⟩
  have hf := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hf
  change m ≤ Module.finrank ℂ (LinearMap.range (D q))
  omega

#print axioms linear_projection_surjective_on_rank_subspace
#print axioms higher_rank_gram_differential_is_open
end PPTRank
