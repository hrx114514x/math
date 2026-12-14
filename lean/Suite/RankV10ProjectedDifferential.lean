import Suite.RankV10ProductZeroDifferential
import Suite.RankV10PointwisePencilDichotomy
import Mathlib.LinearAlgebra.Quotient.Basic

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1600000

/-- A global differential-rank bound n+1 for the affine Gram image forces the
two projected slice evaluations to be dependent at every second input.
This is the exact linear extraction after the source's geometric image bound;
the latter may not be replaced by a rank bound at the old zero locus. -/
theorem projected_slices_pointwise_dependent_of_differential_bound
    {A B E : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (x u v : A) (hx : Function.Injective (C x))
    (hD : ∀ y, Module.finrank ℂ (LinearMap.range (productBilinearDifferential C x y)) ≤
      Module.finrank ℂ B + 1) (y : B) :
    ¬ LinearIndependent ℂ ![(LinearMap.range (C x)).mkQ (C u y),
      (LinearMap.range (C x)).mkQ (C v y)] := by
  classical
  intro hi
  let R := LinearMap.range (C x)
  let p : Fin 2 → E := ![C u y,C v y]
  have hp : LinearIndependent ℂ p := by
    apply LinearIndependent.of_comp R.mkQ
    convert hi using 1
    funext i
    fin_cases i <;> rfl
  let L := Submodule.span ℂ (Set.range p)
  have hLdim : Module.finrank ℂ L = 2 := by
    simpa only [L,Fintype.card_fin] using finrank_span_eq_card hp
  have hRdim : Module.finrank ℂ R = Module.finrank ℂ B :=
    (LinearEquiv.ofInjective (C x) hx).finrank_eq.symm
  have hRL : Disjoint R L := by
    apply Submodule.disjoint_def.mpr
    intro w hwR hwL
    have hpair : Set.range p = {C u y, C v y} := by
      ext a
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp [p]
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    change w ∈ Submodule.span ℂ (Set.range p) at hwL
    rw [hpair] at hwL
    obtain ⟨c,d,hcd⟩ := Submodule.mem_span_pair.mp hwL
    have hq := congrArg R.mkQ hcd
    rw [map_add,map_smul,map_smul,(show R.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero R).mpr hwR)] at hq
    have hd := hi.eq_zero_of_pair hq
    simpa [hd.1,hd.2] using hcd.symm
  let D := LinearMap.range (productBilinearDifferential C x y)
  have hRD : R ≤ D := by
    rintro _ ⟨b,rfl⟩
    refine ⟨(0,b),?_⟩
    change C 0 y + C x b = C x b
    simp
  have hLD : L ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · refine ⟨(u,0),?_⟩
      change C u y + C x 0 = C u y
      simp
    · refine ⟨(v,0),?_⟩
      change C v y + C x 0 = C v y
      simp
  have hd := Submodule.finrank_sup_add_finrank_inf_eq R L
  rw [hRL.eq_bot, finrank_bot, add_zero,hRdim,hLdim] at hd
  have hm := Submodule.finrank_mono (sup_le hRD hLD)
  have hb := hD y
  change Module.finrank ℂ D ≤ Module.finrank ℂ B + 1 at hb
  omega

#print axioms projected_slices_pointwise_dependent_of_differential_bound
end PPTRank
