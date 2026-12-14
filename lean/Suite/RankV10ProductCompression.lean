import Suite.RankV10ProductRangeRow
import Suite.RankV10ProductRowCompression
import Suite.RankMaximalSlice

open scoped Matrix BigOperators InnerProductSpace
namespace PPTRank

/-- For a genuine PPT crossed Gram pair, a nonzero product in the range can
be compressed away in the first space without loss of second support,
provided every nonzero second slice has rank at least two. The rank lower
bound on the compression is obtained from its own actual injective slice. -/
theorem product_in_range_compresses_PPT_surplus
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (e : Basis I ℂ A) (f : Basis J ℂ B)
    (x : I → ℂ) (y : J → ℂ)
    (hn : (fun ij : I × J => x ij.1 * y ij.2) ≠ 0)
    (hr : (fun ij : I × J => x ij.1 * y ij.2) ∈
      LinearMap.range (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2))).mulVecLin)
    (hfull : gramSpan C ⊤ ⊤ = ⊤)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ lam : A →ₗ[ℂ] ℂ, lam ≠ 0 ∧ zeroFiber C (LinearMap.ker lam) = ⊥ ∧
      surplus C (LinearMap.ker lam) + 1 ≤ surplus C ⊤ := by
  obtain ⟨u,lam,beta,hu,hrow⟩ := product_in_gram_range_gives_row C e f x y hn hr
  obtain ⟨hf, hdrop⟩ := product_row_hyperplane_drop C hu hfull hrow htwo
  have hne : lam ≠ 0 := by
    intro he
    rw [he,LinearMap.ker_zero] at hdrop
    exact (lt_irrefl _) hdrop
  have hlocal := local_rank_le_gram_rank
    (compressed_local_rank_bound_from_crossgram C Cp g) (LinearMap.ker lam)
  exact ⟨lam,hne,hf,product_row_hyperplane_surplus_drop C hu hfull hrow htwo hlocal⟩

#print axioms product_in_range_compresses_PPT_surplus
end PPTRank
