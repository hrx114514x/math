import Suite.RankGram
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace
namespace PPTRank

/-- The old-input separation used for an external functional: its not
lying in the span of the core functionals really gives a single old
input that kills every core functional and gives the external value 1. -/
theorem normalized_external_input {U ι : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (lamG : U →ₗ[ℂ] ℂ) (core : ι → U →ₗ[ℂ] ℂ)
    (external : lamG ∉ Submodule.span ℂ (Set.range core)) :
    ∃ u : U, lamG u = 1 ∧ ∀ i, core i u = 0 := by
  have hne : ¬ (⨅ i, LinearMap.ker (core i)) ≤ LinearMap.ker lamG :=
    fun h => external (FiniteDimensional.mem_span_of_iInf_ker_le_ker h)
  obtain ⟨u,hu,hu'⟩ := Set.not_subset.mp hne
  have hnon : lamG u ≠ 0 := fun h => hu' (LinearMap.mem_ker.mpr h)
  have hz (i : ι) : core i u = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu i)
  refine ⟨(lamG u)⁻¹ • u, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hnon]
  · intro i
    rw [map_smul, hz, smul_zero]

section
variable {A U B K L F F' : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
variable {C : A → B → F} {Cp : A → B → F'}

/-- Mixed old/new Gram identities isolate one pure external block from
an inner set of columns on BOTH sides, without assuming the projected
maps are already block diagonal. Reverse orthogonality tests against all
the original inner Gram columns, not just a chosen vector. -/
theorem mixed_equations_external_isolation
    (gram : CrossGram C Cp) (inc : U → A) (l : U → ℂ) (b : K → B) (c : L → B)
    (J : K → F) (Jp : K → F')
    (old : ∀ u x, C (inc u) (b x) = l u • J x)
    (oldp : ∀ u x, Cp (inc u) (b x) = star (l u) • Jp x)
    (u0 : U) (hnorm : l u0 = 1) (kill : ∀ y, C (inc u0) (c y) = 0) :
    (∀ h x y, ⟪J x, C h (c y)⟫_ℂ = 0 ∧ ⟪Cp h (c y), Jp x⟫_ℂ = 0) ∧
    (∀ h u x y, ⟪C (inc u) (c y), C h (b x)⟫_ℂ = 0 ∧
      ⟪Cp h (b x), Cp (inc u) (c y)⟫_ℂ = 0) := by
  have killp (y : L) : Cp (inc u0) (c y) = 0 :=
    (paired_zeros gram (inc u0) (c y)).mp (kill y)
  have forward (h : A) (x : K) (y : L) :
      ⟪J x, C h (c y)⟫_ℂ = 0 ∧ ⟪Cp h (c y), Jp x⟫_ℂ = 0 := by
    constructor
    · have he := gram h (inc u0) (b x) (c y)
      simpa [killp, old, hnorm] using he.symm
    · have he := gram h (inc u0) (c y) (b x)
      simpa [kill, oldp, hnorm] using he
  refine ⟨forward, fun h u x y => ⟨?_,?_⟩⟩
  · have he := gram h (inc u) (c y) (b x)
    rw [oldp, inner_smul_right, (forward h x y).2, mul_zero] at he
    exact he.symm
  · have he := gram h (inc u) (b x) (c y)
    rw [old, inner_smul_left, (forward h x y).1, mul_zero] at he
    exact he

/-- A normalized old external column identifies the two projected
diagonal blocks via their actual mixed Gram inner products. -/
theorem mixed_equations_external_diagonal
    (gram : CrossGram C Cp) (u0 : A) (b : K → B)
    (J : K → F) (Jp : K → F')
    (old : ∀ x, C u0 (b x) = J x)
    (oldp : ∀ x, Cp u0 (b x) = Jp x) :
    ∀ h x y, ⟪J x, C h (b y)⟫_ℂ = ⟪Cp h (b x), Jp y⟫_ℂ := by
  intro h x y
  simpa only [old,oldp] using (gram h u0 (b x) (b y)).symm
end

/-- For linear column slices, the unprimed coordinate block obtained via
the old Gram row embedding is the adjoint of the primed coordinate
block. For isometric embeddings these are precisely the orthogonal
projection coordinates. -/
theorem external_diagonal_adjoint
    {A B K F F' : Type*} [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A → B →ₗ[ℂ] F) (Cp : A → B →ₗ[ℂ] F')
    (gram : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (u0 h : A) (b : K →ₗ[ℂ] B) (J : K →ₗ[ℂ] F) (Jp : K →ₗ[ℂ] F')
    (old : ∀ x, C u0 (b x) = J x) (oldp : ∀ x, Cp u0 (b x) = Jp x) :
    J.adjoint.comp ((C h).comp b) = (Jp.adjoint.comp ((Cp h).comp b)).adjoint := by
  ext y
  apply ext_inner_left ℂ
  intro x
  simp only [LinearMap.adjoint_inner_right, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  exact mixed_equations_external_diagonal gram u0 b J Jp old oldp h x y

#print axioms normalized_external_input
#print axioms mixed_equations_external_isolation
#print axioms mixed_equations_external_diagonal
#print axioms external_diagonal_adjoint
end PPTRank
