import Suite.RankV10ProductContainingExactRankExpansion
import Suite.RankV10InnerRankComparisonProductFree

namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 2700000

/-- The rank bound needed in the literal inner comparison, derived
from the actually constructed q+1 pure rows of the original core. -/
theorem product_containing_surplus_one_actual_primed_rank_le
    {A B E E' I J I₀ : Type} [Fintype I] [Fintype J] [Fintype I₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (fullA : ∀ a,(∀ b,C a b=0)→a=0)
    (dimA : 3≤Module.finrank ℂ A)
    (dimE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (e : Basis I ℂ (⊤ : Submodule ℂ A)) (f : Basis J ℂ B)
    (x : I→ℂ) (y : J→ℂ) (hn : (fun ij : I×J => x ij.1*y ij.2)≠0)
    (hr : (fun ij : I×J => x ij.1*y ij.2)∈
      LinearMap.range (actualGramMatrix (fun ij : I×J=> C (e ij.1) (f ij.2))).mulVecLin)
    (CpLin : A→B→ₗ[ℂ] E') (hCp : ∀ a b,CpLin a b=Cp a b)
    (a : Basis I₀ ℂ A) :
    Module.finrank ℂ (LinearMap.range (partialFirst
      (actualGramMatrix (fun i : I₀×J=>C (a i.1) (f i.2)))).mulVecLin) ≤ Module.finrank ℂ B+1 := by
  classical
  obtain ⟨w,p,q,rows⟩ :=
    product_containing_surplus_one_has_exact_orthonormal_product_rows C Cp g fullA dimA dimE
      htwo e f x y hn hr CpLin hCp
  let L (i : Fin (Module.finrank ℂ B+1)) (j : I₀) := p i (a j)
  let R (i : Fin (Module.finrank ℂ B+1)) (j : J) := q i (f j)
  have hExp : actualGramMatrix (fun i : I₀×J=>C (a i.1) (f i.2))=
      ∑ k,productRowGram (L k) (R k) := by
    ext i j
    change ⟪C (a i.1) (f i.2),C (a j.1) (f j.2)⟫_ℂ=_
    rw [←w.sum_inner_mul_inner,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [←inner_conj_symm (C (a i.1) (f i.2)) (w k),rows,rows]
    rfl
  rw [hExp]
  simpa only [Fintype.card_fin] using product_row_gram_sum_partial_rank_le_card L R

end PPTRank

#print axioms PPTRank.product_containing_surplus_one_actual_primed_rank_le
