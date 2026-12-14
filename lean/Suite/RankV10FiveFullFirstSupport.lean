import Suite.RankV10ThreeDimensionalFibers
namespace PPTRank
open scoped Classical
set_option maxHeartbeats 4000000
/-- The actual five-row quotient has no zero first slice in the
source b*=2 arrangement. The two witness second vectors are the
original common-kernel vector and a vector in the killed class,
not generic test inputs. -/
theorem source_first_zero_plane_quotient_has_full_first_support
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (u : A) (hu : u≠0)
    (v : B) (U : Submodule ℂ A) (hU : U=LinearMap.ker (C.flip v))
    (dim : Module.finrank ℂ U=2) (huU : u∈U)
    (W : Submodule ℂ A) (hW : IsCompl (Submodule.span ℂ {u}) W)
    (w : LinearMap.ker (C u)) (hit : ∃ z : U, C z w≠0) :
    ∀ z : W, (∀ b : LinearMap.ker (C u), C z b=0) → z=0 := by
  intro z hz
  have hv : v∈LinearMap.ker (C u) := by
    have hvU : u∈LinearMap.ker (C.flip v) := hU ▸ huU
    exact hvU
  have hzU : (z:A)∈U := hU.symm ▸
    (show (z:A)∈LinearMap.ker (C.flip v) from hz ⟨v,hv⟩)
  let T := (C.flip (w:B)).comp U.subtype
  let uu : U := ⟨u,huU⟩
  let zz : U := ⟨(z:A),hzU⟩
  have hTu : uu∈LinearMap.ker T := w.2
  have hTz : zz∈LinearMap.ker T := hz w
  have hT : LinearMap.ker T≠⊤ := by
    obtain ⟨a,ha⟩ := hit
    intro h
    exact ha (show a∈LinearMap.ker T from h.symm ▸ Submodule.mem_top)
  have hDim : Module.finrank ℂ (LinearMap.ker T)<2 := by
    have H := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top hT)
    rwa [finrank_top,dim] at H
  have hEq : Submodule.span ℂ {uu}=LinearMap.ker T := by
    have le : Submodule.span ℂ {uu}≤LinearMap.ker T := (Submodule.span_singleton_le_iff_mem _ _).mpr hTu
    have h1 := finrank_span_singleton (K:=ℂ) (show uu≠0 from fun H => hu (congrArg Subtype.val H))
    have H := Submodule.finrank_mono le
    apply Submodule.eq_of_le_of_finrank_eq le
    omega
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hEq.symm ▸ hTz)
  apply Subtype.ext
  have hZ : (z:A)∈Submodule.span ℂ {u} :=
    Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩
  exact (Submodule.disjoint_def.mp hW.disjoint) _ hZ z.2
#print axioms source_first_zero_plane_quotient_has_full_first_support
end PPTRank
