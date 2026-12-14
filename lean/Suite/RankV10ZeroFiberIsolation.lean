import Suite.RankV10ThreeDimensionalFibers
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

open scoped InnerProductSpace
namespace PPTRank

set_option maxHeartbeats 1800000

variable {A B E E' : Type*}
variable [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- A finite dimensional bilinear Gram map is jointly continuous. -/
theorem continuous_uncurry_gram_map (C : A →ₗ[ℂ] B →ₗ[ℂ] E) :
    Continuous (fun p : A × B => C p.1 p.2) := by
  let L := LinearMap.toContinuousLinearMap.toLinearMap.comp C
  have h := (L.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd
  exact h

private theorem unit_smul_exists {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : V) (hv : v ≠ 0) : ∃ t : ℂ, ‖t • v‖ = 1 := by
  refine ⟨(↑‖v‖ : ℂ)⁻¹,?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Each nonzero product zero in first dimension three has a second-input
open neighborhood in which every product zero has the same first line.
This uses the exact PPT orthogonality and compactness, not smoothness of an
algebraic component or polarization of a holomorphic parametrization. -/
theorem zero_fiber_has_locally_constant_first_line
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (hr : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : A) (y : B) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : C x y = 0) :
    ∃ O : Set B, IsOpen O ∧ y ∈ O ∧
      ∀ b ∈ O, ∀ a, C a b = 0 → a ∈ Submodule.span ℂ {x} := by
  classical
  letI : ProperSpace A := FiniteDimensional.proper_rclike ℂ A
  letI : ProperSpace B := FiniteDimensional.proper_rclike ℂ B
  let L := Submodule.span ℂ {x}
  let K := LinearMap.ker (C.flip y)
  have hLK : L ≤ K := Submodule.span_le.mpr (by
    intro a ha
    have he : a = x := ha
    subst a
    exact hxy)
  have hL : Module.finrank ℂ L = 1 := finrank_span_singleton hx
  have hK : Module.finrank ℂ K ≤ 1 :=
    first_zero_fiber_at_most_line_in_dimension_three C hA hr y hy
  have hKL : K = L := by
    symm
    exact Submodule.eq_of_le_of_finrank_eq hLK
      (le_antisymm (Submodule.finrank_mono hLK) (hL ▸ hK))
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl L
  let Z' : Set (A × B) := ((Metric.sphere (0:A) 1 ∩ (W : Set A)) ×ˢ Metric.closedBall (0:B) (‖y‖+1)) ∩
      (fun p : A × B => C p.1 p.2) ⁻¹' (LinearMap.range (C x) : Set E)
  have hZ : IsCompact Z' :=
    (((isCompact_sphere (0:A) 1).inter_right W.closed_of_finiteDimensional).prod
      (isCompact_closedBall (0:B) _)).inter_right
      ((LinearMap.range (C x)).closed_of_finiteDimensional.preimage (continuous_uncurry_gram_map C))
  let Bad : Set B := Prod.snd '' Z'
  have hBad : IsClosed Bad := (hZ.image continuous_snd).isClosed
  have hnot : y ∉ Bad := by
    rintro ⟨⟨u,b⟩,hu,rfl⟩
    have hnorm : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu.1.1.1
    obtain ⟨w,hw⟩ := hu.2
    have ho := (orthog_of_product_zero g hxy u w).1
    rw [show C x w = C u b from hw] at ho
    have hzero := (@inner_self_eq_zero ℂ _ _ _ _).mp ho
    have huL : u ∈ L := hKL ▸ (show u ∈ K from hzero)
    have he := (Submodule.disjoint_def.mp hW.disjoint u huL hu.1.1.2)
    rw [he,norm_zero] at hnorm
    norm_num at hnorm
  let O := Badᶜ ∩ Metric.ball (0:B) (‖y‖+1)
  have hyO : y ∈ O := ⟨hnot,by simp [Metric.mem_ball,dist_zero_right]⟩
  refine ⟨O,hBad.isOpen_compl.inter Metric.isOpen_ball,hyO,?_⟩
  intro b hb a hab
  obtain ⟨v,u,he,_⟩ := Submodule.existsUnique_add_of_isCompl hW a
  by_cases hu : (u : A) = 0
  · simpa [← he,hu] using v.2
  · exfalso
    obtain ⟨t,ht⟩ := unit_smul_exists (u:A) hu
    have huW : t • (u:A) ∈ W := W.smul_mem t u.2
    have hUb : C (u:A) b = -(C (v:A) b) := by
      rw [← he, map_add, LinearMap.add_apply, add_comm, add_eq_zero_iff_eq_neg] at hab
      exact hab
    have hvR : C (v:A) b ∈ LinearMap.range (C x) := by
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp v.2
      refine ⟨r • b,?_⟩
      simp only [← hr,map_smul,LinearMap.smul_apply]
    have huR : C (t • (u:A)) b ∈ LinearMap.range (C x) := by
      rw [map_smul, LinearMap.smul_apply,hUb]
      exact (LinearMap.range (C x)).smul_mem t ((LinearMap.range (C x)).neg_mem hvR)
    have hB : b ∈ Bad := by
      refine ⟨(t • (u:A),b),⟨⟨⟨?_,huW⟩,Metric.ball_subset_closedBall hb.2⟩,huR⟩,rfl⟩
      simpa only [Metric.mem_sphere,dist_zero_right] using ht
    exact hb.1 hB

#print axioms continuous_uncurry_gram_map
#print axioms zero_fiber_has_locally_constant_first_line
end PPTRank
