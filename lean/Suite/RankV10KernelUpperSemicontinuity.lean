import Suite.RankV10ZeroFiberIsolation
import Suite.RankCompression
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

private theorem unit_smul_exists {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : V) (hv : v ≠ 0) : ∃ t : ℂ, ‖t • v‖ = 1 := by
  refine ⟨(↑‖v‖ : ℂ)⁻¹,?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- For any finite-dimensional crossed Gram pair, all first kernels in a
neighborhood of a second input are subspaces of its first kernel.
The statement applies even at rank jumps and at a zero slice. -/
theorem crossed_gram_first_kernels_locally_contained
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (y : B) :
    ∃ O : Set B, IsOpen O ∧ y ∈ O ∧
      ∀ b ∈ O, LinearMap.ker (C.flip b) ≤ LinearMap.ker (C.flip y) := by
  classical
  letI : ProperSpace A := FiniteDimensional.proper_rclike ℂ A
  letI : ProperSpace B := FiniteDimensional.proper_rclike ℂ B
  let K := LinearMap.ker (C.flip y)
  let V := gramSpan C K ⊤
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl K
  let Z' : Set (A × B) := ((Metric.sphere (0:A) 1 ∩ (W : Set A)) ×ˢ Metric.closedBall (0:B) (‖y‖+1)) ∩
      (fun p : A × B => C p.1 p.2) ⁻¹' (V : Set E)
  have hZ : IsCompact Z' :=
    (((isCompact_sphere (0:A) 1).inter_right W.closed_of_finiteDimensional).prod
      (isCompact_closedBall (0:B) _)).inter_right
      (V.closed_of_finiteDimensional.preimage (continuous_uncurry_gram_map C))
  let Bad : Set B := Prod.snd '' Z'
  have hBad : IsClosed Bad := (hZ.image continuous_snd).isClosed
  have hnot : y ∉ Bad := by
    rintro ⟨⟨u,b⟩,hu,rfl⟩
    have hnorm : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu.1.1.1
    have horth (z : E) (hz : z ∈ V) : ⟪z,C u b⟫_ℂ = 0 := by
      change z ∈ gramSpan C K ⊤ at hz
      unfold gramSpan at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨v,hv,w,_,rfl⟩ := hz
        exact (orthog_of_product_zero g (show C v b = 0 from hv) u w).1
      | zero => simp
      | add z w _ _ hz hw => simp [inner_add_left,hz,hw]
      | smul r z _ hz => simp [inner_smul_left,hz]
    have hzero := (@inner_self_eq_zero ℂ _ _ _ _).mp (horth _ hu.2)
    have he := Submodule.disjoint_def.mp hW.disjoint u (show u ∈ K from hzero) hu.1.1.2
    rw [he,norm_zero] at hnorm
    norm_num at hnorm
  let O := Badᶜ ∩ Metric.ball (0:B) (‖y‖+1)
  have hyO : y ∈ O := ⟨hnot,by simp [Metric.mem_ball,dist_zero_right]⟩
  refine ⟨O,hBad.isOpen_compl.inter Metric.isOpen_ball,hyO,?_⟩
  intro b hb a hab
  change C a b = 0 at hab
  obtain ⟨v,u,he,_⟩ := Submodule.existsUnique_add_of_isCompl hW a
  by_cases hu : (u : A) = 0
  · simpa [← he,hu] using v.2
  · exfalso
    obtain ⟨t,ht⟩ := unit_smul_exists (u:A) hu
    have huW : t • (u:A) ∈ W := W.smul_mem t u.2
    have hUb : C (u:A) b = -(C (v:A) b) := by
      rw [← he, map_add, LinearMap.add_apply, add_comm, add_eq_zero_iff_eq_neg] at hab
      exact hab
    have hvR : C (v:A) b ∈ V := Submodule.subset_span ⟨v,v.2,b,Submodule.mem_top,rfl⟩
    have huR : C (t • (u:A)) b ∈ V := by
      rw [map_smul, LinearMap.smul_apply,hUb]
      exact V.smul_mem t (V.neg_mem hvR)
    have hB : b ∈ Bad := by
      refine ⟨(t • (u:A),b),⟨⟨⟨?_,huW⟩,Metric.ball_subset_closedBall hb.2⟩,huR⟩,rfl⟩
      simpa only [Metric.mem_sphere,dist_zero_right] using ht
    exact hb.1 hB

#print axioms crossed_gram_first_kernels_locally_contained
end PPTRank
