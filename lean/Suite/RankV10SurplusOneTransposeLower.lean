import Suite.RankV10EqualRankExpansion
import Suite.RankV10ProductExpansionRank

open scoped Matrix InnerProductSpace BigOperators
namespace PPTRank

/-- The old side of the surplus-one comparison: if the partial transpose
has a fully supported crossed Gram realization, its Gram rank cannot
be at most its second local rank while the original rank is larger.
This is the equality-rank short expansion obstruction, not the separate
rank upper bound for an irreducible product-free three-by-q core. -/
theorem partial_transpose_surplus_one_lower
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (D : A →ₗ[ℂ] B →ₗ[ℂ] E) (Dp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => D a b) (fun a b => Dp a b))
    (fullB : ∀ b, (∀ a, D a b = 0) → b = 0)
    (e : Basis I ℂ A) (f : Basis J ℂ B)
    (M : Matrix (I × J) (I × J) ℂ)
    (hPT : partialFirst M = actualGramMatrix (fun ij : I × J => D (e ij.1) (f ij.2)))
    (ho : Module.finrank ℂ B < Module.finrank ℂ (LinearMap.range M.mulVecLin)) :
    Module.finrank ℂ B < Module.finrank ℂ E := by
  by_contra hn
  have hle : Module.finrank ℂ E ≤ Module.finrank ℂ B := Nat.le_of_not_gt hn
  obtain ⟨a,ha⟩ := exists_injective_ppt_slice D (fun a b => Dp a b) g fullB
  have heq := (LinearEquiv.ofInjective (D a) ha).finrank_eq
  have hl := Submodule.finrank_le (LinearMap.range (D a))
  have hd : Module.finrank ℂ E = Module.finrank ℂ B := hle.antisymm (heq.le.trans hl)
  obtain ⟨x,y,hy⟩ := equal_second_support_rank_has_pure_product_expansion D Dp g fullB hd e f
  have hinv : partialFirst (partialFirst M) = M := by
    ext i j
    rfl
  have ht := partial_transpose_rank_le_product_expansion_length x y
  rw [← hy, ← hPT,hinv] at ht
  exact (Nat.not_le_of_lt ho) (ht.trans_eq (Fintype.card_fin _))

#print axioms partial_transpose_surplus_one_lower
end PPTRank
