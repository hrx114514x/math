import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

noncomputable section
open scoped BigOperators
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

def fixedConvexComb (s : Set E) (n : ℕ) : Set E :=
  (fun p : (Fin n→ℝ) × (Fin n→E) => ∑ i,p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ Set.pi Set.univ (fun _ : Fin n => s))

theorem fixedConvexComb_compact {s : Set E} (hs : IsCompact s) (n : ℕ) :
    IsCompact (fixedConvexComb s n) := by
  apply (IsCompact.prod (isCompact_stdSimplex (Fin n)) (isCompact_univ_pi (fun _ : Fin n => hs))).image
  fun_prop

theorem compact_finiteDimensional_convexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let D := Module.finrank ℝ E + 1
  have eq : convexHull ℝ s = ⋃ n ∈ Finset.range (D+1),fixedConvexComb s n := by
    ext x
    simp only [Set.mem_iUnion,exists_prop]
    constructor
    · intro hx
      obtain ⟨I,fI,z,w,hz,hi,wp,wt,wx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      letI := fI
      let e := Fintype.equivFin I
      let n := Fintype.card I
      have bound := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      refine ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le bound),?_⟩
      refine ⟨(w ∘ e.symm,z ∘ e.symm),⟨⟨fun j => (wp _).le,?_⟩,?_⟩,?_⟩
      · simp only [Function.comp_apply]
        rw [Equiv.sum_comp e.symm w]
        exact wt
      · intro j _
        exact hz ⟨e.symm j,rfl⟩
      · simp only [Function.comp_apply]
        rw [Equiv.sum_comp e.symm (fun j => w j • z j)]
        exact wx
    · rintro ⟨n,_,⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2 (fun i _ =>
        subset_convexHull ℝ s (hz i (Set.mem_univ _)))
  rw [eq]
  exact (Finset.finite_toSet (Finset.range (D+1))).isCompact_biUnion
    (fun n _ => fixedConvexComb_compact hs n)

#print axioms compact_finiteDimensional_convexHull
