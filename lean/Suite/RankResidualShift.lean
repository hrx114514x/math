import Suite.RankMaximalSlice
import Mathlib.Analysis.InnerProductSpace.Projection

open scoped InnerProductSpace
namespace PPTRank

section
variable {A B F F' : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

/-- Crossed Gram geometry puts the image of any unused old second input
into the actual orthogonal complement of the old Gram space. -/
theorem unused_second_image_orthogonal
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A) (h : A) {y : B} (hy : y ∈ zeroFiber C U) :
    C h y ∈ (gramSpan C U ⊤)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  unfold gramSpan at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
      rcases hv with ⟨a,ha,b,_,rfl⟩
      exact (orthog_of_product_zero gram (mem_zeroFiber.mp hy a ha) h b).1
  | zero => simp
  | add v w hv hw ihv ihw => simp [inner_add_left,ihv,ihw]
  | smul c v hv ih => simp [inner_smul_left,ih]

/-- Rank-bound.tex §3: the shifted residual has the correct dimension,
with the shift explicitly linear in the second input for a fixed good
first input. This construction uses the actual old Gram space, not an
assumed residual-correction matrix. -/
theorem actual_rank_residual_shift
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (full : ∀ y, (∀ a, C a y = 0) → y = 0)
    (U : Submodule ℂ A) (d : ℕ)
    (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d) :
    let V := zeroFiber C U
    let S := gramSpan C U ⊤
    ∃ (h : A) (shift : B →ₗ[ℂ] V) (R : Submodule ℂ Sᗮ),
      Function.Injective (C h) ∧
      (∀ b : B, (Sᗮ).orthogonalProjection (C h (b - (shift b : B))) ∈ R) ∧
      Module.finrank ℂ R + surplus C U = d := by
  classical
  let V := zeroFiber C U
  let S := gramSpan C U ⊤
  obtain ⟨h,hh⟩ := exists_injective_ppt_slice C Cp gram full
  let N : B →ₗ[ℂ] Sᗮ := Sᗮ.orthogonalProjection.toLinearMap.comp (C h)
  let I : V →ₗ[ℂ] Sᗮ := N.domRestrict V
  have hI (v : V) : ((I v : Sᗮ) : F) = C h v.1 := by
    have hv := unused_second_image_orthogonal C Cp gram U h v.2
    change (Sᗮ.orthogonalProjection (C h v.1) : F) = C h v.1
    exact (Submodule.orthogonalProjection_eq_self_iff).mpr hv
  have inj : Function.Injective I := by
    intro v w he
    apply Subtype.ext
    apply hh
    simpa only [hI] using congrArg (fun a : Sᗮ => a.1) he
  let T := LinearMap.range I
  let eqv : V ≃ₗ[ℂ] T := LinearEquiv.ofInjective I inj
  let shift : B →ₗ[ℂ] V :=
    eqv.symm.toLinearMap.comp (T.orthogonalProjection.toLinearMap.comp N)
  refine ⟨h,shift,Tᗮ,hh,?_,?_⟩
  · intro b
    have he : I (shift b) = (T.orthogonalProjection (N b) : Sᗮ) := by
      change (eqv (eqv.symm (T.orthogonalProjection (N b))) : Sᗮ) = _
      rw [LinearEquiv.apply_symm_apply]
    change N (b - (shift b : B)) ∈ Tᗮ
    rw [map_sub]
    change N b - I (shift b) ∈ Tᗮ
    rw [he]
    exact T.sub_orthogonalProjection_mem_orthogonal (N b)
  · have hV := eqv.finrank_eq
    have hS := S.finrank_add_finrank_orthogonal
    have hT := T.finrank_add_finrank_orthogonal
    have hB := Submodule.finrank_le V
    have hl := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C Cp gram) U
    change Module.finrank ℂ B - Module.finrank ℂ V ≤ Module.finrank ℂ S at hl
    change Module.finrank ℂ Tᗮ +
      (Module.finrank ℂ S - (Module.finrank ℂ B - Module.finrank ℂ V)) = d
    omega

#print axioms unused_second_image_orthogonal
#print axioms actual_rank_residual_shift
end
end PPTRank
