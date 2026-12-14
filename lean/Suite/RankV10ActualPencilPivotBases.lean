import Suite.RankV10ActualPencilPivotSplittings
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Basis

namespace PPTRank
open scoped Matrix
set_option maxHeartbeats 2100000

/-- Given the literal kernel and quotient bases that make the
first-order normal pencil injective, extend them to full bases in
which the constant block is (1,0;0,0) and the normal coordinates
are still exactly those of the chosen quotient basis. -/
theorem actual_slice_has_pivot_bases
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F] {p k : ℕ}
    (T : B →ₗ[ℂ] F)
    (bR : Basis (Fin p) ℂ (LinearMap.range T))
    (bK : Basis (Fin k) ℂ (LinearMap.ker T))
    (fQ : Basis (Fin (k+1)) ℂ (F ⧸ LinearMap.range T)) :
    ∃ (b : Basis (Fin p ⊕ Fin k) ℂ B) (f : Basis (Fin p ⊕ Fin (k+1)) ℂ F),
      (∀ i, b (Sum.inr i) = bK i) ∧
      (∀ i z, f.repr z (Sum.inr i) = fQ.repr ((LinearMap.range T).mkQ z) i) ∧
      (∀ i, T (b (Sum.inl i)) = f (Sum.inl i)) := by
  classical
  obtain ⟨g,h,hK,hR,hQ,hT⟩ := actual_slice_has_kernel_range_quotient_splittings T
  let b := (bR.prod bK).map g
  let f := (bR.prod fQ).map h
  have hb₁ (i : Fin p) : b (Sum.inl i) = g (bR i,0) := by
    rw [Basis.map_apply]
    congr 1
    exact Prod.ext (Basis.prod_apply_inl_fst _ _ _) (Basis.prod_apply_inl_snd _ _ _)
  have hb₂ (i : Fin k) : b (Sum.inr i) = g (0,bK i) := by
    rw [Basis.map_apply]
    congr 1
    exact Prod.ext (Basis.prod_apply_inr_fst _ _ _) (Basis.prod_apply_inr_snd _ _ _)
  have hf₁ (i : Fin p) : f (Sum.inl i) = h (bR i,0) := by
    rw [Basis.map_apply]
    congr 1
    exact Prod.ext (Basis.prod_apply_inl_fst _ _ _) (Basis.prod_apply_inl_snd _ _ _)
  refine ⟨b,f,fun i => (hb₂ i).trans (hK (bK i)),?_ ,?_⟩
  · intro i z
    change (bR.prod fQ).repr (h.symm z) (Sum.inr i) = _
    rw [Basis.prod_repr_inr,hQ]
  · intro i
    rw [hb₁,hf₁,hT]

#print axioms actual_slice_has_pivot_bases
end PPTRank
