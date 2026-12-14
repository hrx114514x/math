import Suite.RankV10LiteralEdgeBoundBase
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 900000

/-- The common kernel of the actual first core functionals is
exactly the kernel of the chosen effective first projection. -/
theorem actual_core_dual_annihilator_readout
    {U T : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f) :
    Module.finrank ℂ (LinearMap.ker f).dualAnnihilator=Module.finrank ℂ T ∧
    ∀ u : U,(∀ w : (LinearMap.ker f).dualAnnihilator,w.1 u=0)↔f u=0 := by
  classical
  constructor
  · have he := (Subspace.quotEquivAnnihilator (LinearMap.ker f)).finrank_eq
    have hh := (f.quotKerEquivOfSurjective hf).finrank_eq
    exact he.symm.trans hh
  · intro u
    constructor
    · intro h
      apply Classical.byContradiction
      intro hne
      let b := Module.finBasis ℂ T
      obtain ⟨i,hi⟩ : ∃ i,b.coord i (f u)≠0 := by
        by_contra! H
        apply hne
        apply b.repr.injective
        change b.repr (f u)=b.repr 0
        ext i
        simp [←Basis.coord_apply,H i]
      let l := (b.coord i).comp f
      have hl : l∈(LinearMap.ker f).dualAnnihilator :=
        (Submodule.mem_dualAnnihilator l).mpr fun v hv => by
          change b.coord i (f v)=0
          rw [LinearMap.mem_ker.mp hv,map_zero]
      exact hi (h ⟨l,hl⟩)
    · intro h w
      exact (Submodule.mem_dualAnnihilator w.1).mp w.2 u (LinearMap.mem_ker.mpr h)

/-- In the source external ledger for a retained core, the counted
first dimension is its true effective first rank. The inner functional
space is constructed from the actual surjective first projection. -/
theorem actual_external_count_bounds_effective_core_first_dimension
    {A B E E' T ι : Type} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (l : ι→U→ₗ[ℂ] ℂ) (ext : ∀ i,l i ∉ (LinearMap.ker f).dualAnnihilator)
    (distinct : ∀ i j,i≠j→¬∃ c : ℂ,l i=c • l j)
    (n : ι → Type) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)] [∀ i,Nonempty (n i)]
    (emb : ∀ i,EuclideanSpace ℂ (n i)→ₗ[ℂ] B)
    (P : ∀ i,B→ₗ[ℂ] EuclideanSpace ℂ (n i))
    (hP : ∀ i x,P i (emb i x)=x)
    (crossP : ∀ i j,i≠j→∀ x,P i (emb j x)=0)
    (J : ∀ i,EuclideanSpace ℂ (n i)→ₗᵢ[ℂ] E)
    (old : ∀ (u : U) i x,C u (emb i x)=l i u • J i x)
    (rem : B→ₗ[ℂ] B)
    (split : ∀ y,y=rem y+∑ i,emb i (P i y))
    (inner : ∀ u : U,f u=0→∀ y,C u (rem y)=0)
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    Module.finrank ℂ U+surplus C U≤Module.finrank ℂ T+d := by
  obtain ⟨hT,hAnn⟩ := actual_core_dual_annihilator_readout f hf
  obtain ⟨hU,hExt⟩ := row_exclusion_external_count_of_core_span
    C Cp g fullA fullB noRows U (LinearMap.ker f).dualAnnihilator l ext distinct n emb P hP
    crossP J old rem split (fun u hu => inner u ((hAnn u).mp hu)) d dimE
  rw [hT] at hU
  omega

#print axioms actual_core_dual_annihilator_readout
#print axioms actual_external_count_bounds_effective_core_first_dimension
end PPTRank
