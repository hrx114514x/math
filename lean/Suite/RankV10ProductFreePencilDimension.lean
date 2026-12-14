import Suite.RankV10CommonEigen

namespace PPTRank

/-- The product-free two-by-k image lower bound, proved by an
actual eigenvector if the target has at most k dimensions. This is
the source's projective dimension estimate in the pencil case, with
no projective dimension theorem used. -/
theorem product_free_two_slice_target_dimension
    {B E : Type*} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (S T : B →ₗ[ℂ] E) (hS : Function.Injective S)
    (hfree : ∀ r : ℂ, Function.Injective (T-r • S)) :
    Module.finrank ℂ B + 1 ≤ Module.finrank ℂ E := by
  by_contra hn
  have he := (LinearEquiv.ofInjective S hS).finrank_eq
  have hr := Submodule.finrank_le (LinearMap.range S)
  have hdim : Module.finrank ℂ B = Module.finrank ℂ E := by omega
  have hs : Function.Surjective S :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hS
  let L : B ≃ₗ[ℂ] E := LinearEquiv.ofBijective S ⟨hS,hs⟩
  let M : B →ₗ[ℂ] B := L.symm.toLinearMap.comp T
  have hM (y : B) : S (M y) = T y := L.apply_symm_apply _
  obtain ⟨y,hy,ht⟩ := exists_joint_eigenvector_commuting (fun _ : Unit => M) (fun _ _ => Commute.refl _)
  obtain ⟨r,h⟩ := ht ()
  have hz : (T-r • S) y = 0 := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,← hM y,h,map_smul,sub_self]
  apply hy
  apply hfree r
  simpa using hz

#print axioms product_free_two_slice_target_dimension
end PPTRank
