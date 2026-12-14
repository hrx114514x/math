import Suite.RankV10ArbitraryZeroRectangles
import Mathlib.Analysis.InnerProductSpace.Projection

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1800000

variable {A B E E' : Type*}
variable [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- The residual operator on extra first directions, projected
orthogonally away from the old crossed Gram span. -/
noncomputable def residualOnComplement (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U H : Submodule ℂ A) :
    H →ₗ[ℂ] zeroFiber C U →ₗ[ℂ] E :=
  let W := gramSpan C U ⊤
  let P : E →ₗ[ℂ] E := W.subtype.comp W.orthogonalProjection.toLinearMap
  (LinearMap.id - P).compRight.comp
    ((LinearMap.domRestrict' (zeroFiber C U)).comp (C.comp H.subtype))

/-- The exact residual hit by the simultaneous-shift Cramer argument equals
the restricted original map on the old second zero fiber. Its rank-loss set
is covered by finitely many actual codimension-two linear spaces if rank-one
opposite slices have been excluded. -/
theorem residual_first_rank_drop_finite_codim_two
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (U H : Submodule ℂ A) (hUH : IsCompl U H)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    (∀ (h : H) (b : zeroFiber C U), residualOnComplement C U H h b = C h b) ∧
    ∃ t : Finset (Submodule ℂ H),
      (∀ K ∈ t, Module.finrank ℂ K + 2 ≤ Module.finrank ℂ H) ∧
      (∀ h, ¬ Function.Injective (residualOnComplement C U H h) → ∃ K ∈ t, h ∈ K) := by
  classical
  let W := gramSpan C U ⊤
  let V := zeroFiber C U
  let D : H →ₗ[ℂ] V →ₗ[ℂ] E := (LinearMap.domRestrict' V).comp (C.comp H.subtype)
  have hEq (h : H) (b : V) : residualOnComplement C U H h b = D h b := by
    have horth : C h b ∈ Wᗮ := by
      apply (Submodule.mem_orthogonal _ _).mpr
      intro z hz
      change z ∈ gramSpan C U ⊤ at hz
      unfold gramSpan at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a,ha,v,_,rfl⟩ := hz
        exact (orthog_of_product_zero g (mem_zeroFiber.mp b.2 a ha) h v).1
      | zero => simp
      | add u v hu hv ihu ihv => simp [inner_add_left,ihu,ihv]
      | smul t v hv ih => simp [inner_smul_left,ih]
    have hz : W.orthogonalProjection (C h b) = 0 := Submodule.orthogonalProjection_eq_zero_iff.mpr horth
    change C h b - (W.orthogonalProjection (C h b) : E) = C h b
    rw [hz]
    simp
  refine ⟨hEq,?_⟩
  have gD : CrossGram (fun a b => D a b) (fun a b => Cp a b) :=
    fun a c b d => g a c b d
  have hr (b : V) (hb : b ≠ 0) : 2 ≤ Module.finrank ℂ (LinearMap.range (D.flip b)) := by
    have he : LinearMap.range (D.flip b) = LinearMap.range (C.flip (b:B)) := by
      ext z
      constructor
      · rintro ⟨h,rfl⟩
        exact ⟨(h:A),rfl⟩
      · rintro ⟨a,rfl⟩
        obtain ⟨u,h,hEq',_⟩ := Submodule.existsUnique_add_of_isCompl hUH a
        refine ⟨h,?_⟩
        change C h b = C a b
        rw [← hEq',map_add,LinearMap.add_apply,mem_zeroFiber.mp b.2 u u.2,zero_add]
    rw [he]
    exact htwo b (fun hb' => hb (Subtype.ext hb'))
  obtain ⟨t,ht,hcover⟩ := crossed_gram_rank_drop_finite_codim_two D _ gD hr
  refine ⟨t,ht,fun h hh => hcover h ?_⟩
  intro hi
  exact hh (by simpa only [show residualOnComplement C U H h = D h from LinearMap.ext (hEq h)] using hi)

#print axioms residual_first_rank_drop_finite_codim_two
end PPTRank
