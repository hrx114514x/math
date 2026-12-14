import Suite.RankV10SurplusOneTransposeLower
import Suite.RankV10ReverseCrossedGram

open scoped Matrix InnerProductSpace BigOperators
namespace PPTRank

/-- In the literal original crossed Gram model, the actual partial transpose
matrix has rank above the second support whenever the original rank does. -/
theorem literal_partial_transpose_surplus_one_lower
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullB : ∀ b, (∀ a, C a b = 0) → b = 0)
    (e : Basis I ℂ A) (f : Basis J ℂ B)
    (hs : Submodule.span ℂ (Set.range (fun ij : I × J => Cp (e ij.1) (f ij.2))) = ⊤)
    (ho : Module.finrank ℂ B < Module.finrank ℂ (LinearMap.range
      (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2))).mulVecLin)) :
    Module.finrank ℂ B < Module.finrank ℂ (LinearMap.range
      (partialFirst (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2)))).mulVecLin) := by
  obtain ⟨D,Dp,gD,bD,hD⟩ := reverse_crossed_gram_for_partial_first C Cp g fullB e f
  have hL := partial_transpose_surplus_one_lower D Dp gD bD e f _ hD ho
  have hp : partialFirst (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2))) =
      actualGramMatrix (fun ij : I × J => Cp (e ij.1) (f ij.2)) := by
    apply Matrix.ext
    intro i j
    exact (g (e i.1) (e j.1) (f i.2) (f j.2)).symm
  rw [hp,matrix_gram_range_finrank_eq_column_span,hs,finrank_top]
  exact hL

/-- Separable short-expansion branch of the surplus-one comparison.
A genuine q+1-term product expansion of the new matrix is sufficient
for its partial-transpose rank not to exceed the old one. -/
theorem short_product_expansion_transpose_rank_le_old
    {I J K I₀ J₀ : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype I₀] [Fintype J₀]
    (a : K → I → ℂ) (b : K → J → ℂ)
    (old : Matrix (I₀ × J₀) (I₀ × J₀) ℂ) (q : ℕ)
    (hk : Fintype.card K ≤ q+1)
    (ho : q < Module.finrank ℂ (LinearMap.range (partialFirst old).mulVecLin)) :
    Module.finrank ℂ (LinearMap.range
      (partialFirst (∑ k, productRowGram (a k) (b k))).mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range (partialFirst old).mulVecLin) :=
  (partial_transpose_rank_le_product_expansion_length a b).trans (hk.trans (Nat.succ_le_of_lt ho))

#print axioms literal_partial_transpose_surplus_one_lower
#print axioms short_product_expansion_transpose_rank_le_old
end PPTRank
