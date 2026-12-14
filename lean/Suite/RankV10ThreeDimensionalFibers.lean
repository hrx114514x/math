import Suite.RankV10FiniteFibers

namespace PPTRank
set_option maxHeartbeats 1100000

/-- In first dimension three, excluding second-slice ranks below two
makes every nonzero second vector's first kernel at most a line. -/
theorem first_zero_fiber_at_most_line_in_dimension_three
    {A B F : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F)
    (hA : Module.finrank ℂ A = 3)
    (rank : ∀ b, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (b : B) (hb : b ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (C.flip b)) ≤ 1 := by
  have hd := (C.flip b).finrank_range_add_finrank_ker
  have hr := rank b hb
  omega

/-- Actual distinct first projective directions in the source's
three-dimensional first support have disjoint second zero fibers
off zero, without assumptions on component enumeration or Chern counts. -/
theorem distinct_first_lines_have_disjoint_second_fibers
    {A B F : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F)
    (hA : Module.finrank ℂ A = 3)
    (rank : ∀ b, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (a c : A) (ha : a ≠ 0) (hc : c ≠ 0)
    (hd : Submodule.span ℂ {a} ≠ Submodule.span ℂ {c}) :
    Disjoint (LinearMap.ker (C a)) (LinearMap.ker (C c)) := by
  rw [Submodule.disjoint_def]
  intro b hba hbc
  apply Classical.byContradiction
  intro hb
  let K := LinearMap.ker (C.flip b)
  have haK : a ∈ K := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hba)
  have hcK : c ∈ K := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hbc)
  have hda : Module.finrank ℂ (Submodule.span ℂ {a}) = 1 := finrank_span_singleton ha
  have hdc : Module.finrank ℂ (Submodule.span ℂ {c}) = 1 := finrank_span_singleton hc
  have hKa : Submodule.span ℂ {a} ≤ K := Submodule.span_le.mpr (by simpa using haK)
  have hKc : Submodule.span ℂ {c} ≤ K := Submodule.span_le.mpr (by simpa using hcK)
  have hk : Module.finrank ℂ K ≤ 1 := first_zero_fiber_at_most_line_in_dimension_three C hA rank b hb
  have hkl : 1 ≤ Module.finrank ℂ K := hda ▸ Submodule.finrank_mono hKa
  have hke : Module.finrank ℂ K = 1 := le_antisymm hk hkl
  exact hd ((Submodule.eq_of_le_of_finrank_eq hKa (hda.trans hke.symm)).trans
    (Submodule.eq_of_le_of_finrank_eq hKc (hdc.trans hke.symm)).symm)

#print axioms first_zero_fiber_at_most_line_in_dimension_three
#print axioms distinct_first_lines_have_disjoint_second_fibers
end PPTRank
