import Suite.RankGram
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace PPTRank
open Filter
open scoped InnerProductSpace Topology

section
variable {A B E E' : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

private theorem slope_at_zero (a δ : A) :
    HasDerivAt (fun t : ℂ => a+t•δ) δ 0 := by
  simpa using ((hasDerivAt_id (0:ℂ)).smul_const δ).const_add a

/-- At a crossed-Gram product zero, a tangent identity with a moving
second coordinate must vanish term by term, not just after addition. -/
theorem zero_divisor_tangent_annihilates_second
    (C : A →L[ℂ] B →L[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (a δ : A) (b : ℂ → B) (z : ℂ → E) (p : ℂ → ℂ)
    {db : B} {dz : E}
    (hb : HasDerivAt b db 0) (hz : HasDerivAt z dz 0)
    (hp : HasDerivAt p 0 0) (hp₀ : p 0 = 0)
    (factor : (fun t => C (a+t•δ) (b t)) =ᶠ[𝓝 0] fun t => p t • z t) :
    C δ (b 0) = 0 := by
  have f0 : C a (b 0)=0 := by
    have E := Filter.EventuallyEq.eq_of_nhds factor
    simpa [hp₀] using E
  have ca : HasDerivAt (fun t : ℂ => C (a+t•δ)) (C δ) 0 :=
    C.hasFDerivAt.comp_hasDerivAt 0 (slope_at_zero a δ)
  have dh := ca.clm_apply hb
  have rh := (hp.smul hz).congr_of_eventuallyEq factor
  have hx := dh.unique rh
  simp only [zero_smul,zero_add,hp₀,smul_zero,add_zero] at hx
  have orth := (orthog_of_product_zero g f0 δ db).1
  have eq : C δ (b 0) = -C a db := by
    have h' : C δ (b 0)+C a db=0 := by simpa [add_comm] using hx
    exact eq_neg_of_add_eq_zero_left h'
  rw [eq,inner_neg_right,neg_eq_zero] at orth
  exact eq.trans (neg_eq_zero.mpr (inner_self_eq_zero.mp orth))

/-- Tangent annihilation on a hyperplane of a complement, plus the
actual old vanishing, forces rank at most one on the original domain. -/
theorem old_plus_hyperplane_gives_rank_one
    [FiniteDimensional ℂ E]
    (C : A →L[ℂ] B →L[ℂ] E) (b : B) (U H : Submodule ℂ A)
    (L : A →ₗ[ℂ] ℂ)
    (splitA : ∀ a : A, ∃ u ∈ U, ∃ h ∈ H, u+h=a)
    (old : ∀ u ∈ U,C u b=0)
    (tangent : ∀ h ∈ H,L h=0 → C h b=0)
    (hz : ∃ h ∈ H,L h≠0) (support : ∃ a : A,C a b≠0) :
    Module.finrank ℂ (LinearMap.range (C.flip b).toLinearMap)=1 := by
  obtain ⟨d,hd,hLd⟩ := hz
  let v := C d b
  have slice (a : A) : ∃ c : ℂ, C a b=c • v := by
    obtain ⟨u,hu,h,hh,rfl⟩ := splitA a
    let c := L h / L d
    have same : c * L d=L h := div_mul_cancel₀ _ hLd
    have ht : C (h-c•d) b=0 := tangent _ (H.sub_mem hh (H.smul_mem c hd)) (by
      rw [map_sub,map_smul,smul_eq_mul,same,sub_self])
    refine ⟨c,?_⟩
    rw [map_add,ContinuousLinearMap.add_apply,old _ hu,zero_add]
    rw [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,sub_eq_zero] at ht
    exact ht
  have hv : v≠0 := by
    rintro z
    obtain ⟨a,ha⟩ := support
    obtain ⟨c,hc⟩ := slice a
    rw [z,smul_zero] at hc
    exact ha hc
  have eRange : LinearMap.range (C.flip b).toLinearMap = ℂ ∙ v := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      obtain ⟨c,hc⟩ := slice a
      change C a b ∈ _
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · apply Submodule.span_le.mpr
      intro w hw
      have heq : w=v := hw
      rw [heq]
      exact ⟨d,rfl⟩
  rw [eRange]
  exact finrank_span_singleton hv

end
end PPTRank

#print axioms PPTRank.zero_divisor_tangent_annihilates_second
#print axioms PPTRank.old_plus_hyperplane_gives_rank_one
