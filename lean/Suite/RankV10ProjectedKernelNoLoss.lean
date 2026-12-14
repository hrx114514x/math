import Suite.RankV10ProjectedComponentLeadingPencil

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 1800000

/-- A normal-preserving projected slice retains the exact old kernel,
because its entire image is contained in the old normal at any
nonzero second direction in that kernel. -/
theorem projected_slice_retains_old_kernel
    {A B E F : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [AddCommGroup F] [Module ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Q : E →ₗ[ℂ] F)
    (x : A) (y : B) (hy : C x y = 0)
    (hKeep : Disjoint (LinearMap.ker Q) (LinearMap.range (productBilinearDifferential C x y))) :
    LinearMap.ker (Q.comp (C x)) = LinearMap.ker (C x) := by
  ext b
  constructor
  · intro h
    have hw : C x b ∈ LinearMap.range (productBilinearDifferential C x y) := by
      refine ⟨(0,b),?_⟩
      simp [productBilinearDifferential]
    have hh := Submodule.disjoint_def.mp hKeep (C x b) h hw
    exact LinearMap.mem_ker.mpr hh
  · intro h
    change Q (C x b) = 0
    rw [LinearMap.mem_ker.mp h,map_zero]

#print axioms projected_slice_retains_old_kernel
end PPTRank
