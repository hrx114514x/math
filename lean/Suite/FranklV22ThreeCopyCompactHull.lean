import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace FranklV22ThreeCopyCompactHull
open Set Finset
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

def fixedComb (s : Set E) (n : ℕ) : Set E :=
  (fun wx : (Fin n→ℝ)×(Fin n→E) => ∑ i,wx.1 i • wx.2 i) ''
    ((stdSimplex ℝ (Fin n)) ×ˢ ((Set.univ : Set (Fin n)).pi (fun _ => s)))

theorem fixedComb_compact {s : Set E} (hs : IsCompact s) (n : ℕ) :
    IsCompact (fixedComb s n) := by
  unfold fixedComb
  apply ((isCompact_stdSimplex (Fin n)).prod (isCompact_univ_pi (fun _ => hs))).image
  apply continuous_finset_sum _
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

theorem compact_convexHull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let D := Module.finrank ℝ E+2
  have h : convexHull ℝ s = ⋃ n : Fin D, fixedComb s n := by
    ext x
    constructor
    · intro hx
      obtain ⟨I,hI,z,w,hzs,ha,hw,hwt,hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
      letI : Fintype I := hI
      let e := Fintype.equivFin I
      have hD : Fintype.card I<D := by
        have hh := ha.card_le_finrank_succ
        have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        unfold D
        omega
      apply Set.mem_iUnion.mpr
      refine ⟨⟨Fintype.card I,hD⟩,⟨(w ∘ e.symm,z ∘ e.symm),⟨?_,?_⟩,?_⟩⟩
      · refine ⟨fun i => (hw _).le,?_⟩
        exact (e.symm.sum_comp w).trans hwt
      · intro i _
        exact hzs ⟨e.symm i,rfl⟩
      · exact (e.symm.sum_comp (fun i => w i • z i)).trans hwz
    · intro hx
      obtain ⟨n,⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩⟩ := Set.mem_iUnion.mp hx
      exact (convex_convexHull ℝ s).sum_mem (t:=univ) (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ s (hz i (mem_univ i)))
  rw [h]
  exact isCompact_iUnion (fun n => fixedComb_compact hs n)

end
end FranklV22ThreeCopyCompactHull
#print axioms FranklV22ThreeCopyCompactHull.compact_convexHull
