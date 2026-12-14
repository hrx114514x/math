import Suite.RankCompression
import Suite.RankDescent

namespace PPTRank
section
variable {A B E E' : Type*}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- The dimension theorem for product-free kernels, as used in the paper.
Its projective-geometric justification is not part of this module. -/
def ProductFreeDimensionBound (C : A →ₗ[ℂ] B →ₗ[ℂ] E) : Prop :=
  ∀ (X : Submodule ℂ A) (Y : Submodule ℂ B),
    0 < Module.finrank ℂ X → 0 < Module.finrank ℂ Y →
    (∀ a ∈ X, a ≠ 0 → ∀ b ∈ Y, b ≠ 0 → C a b ≠ 0) →
    Module.finrank ℂ X + Module.finrank ℂ Y - 1 ≤ Module.finrank ℂ (gramSpan C X Y)

/-- The large-core descent branch, once a maximal fiber of codimension at
least two is supplied. Combines maximality, orthogonality, and the two
documented dimension inputs with the exact descent cost of RankDescent. -/
theorem maximal_rectangle_compressionStep
    {C : A →ₗ[ℂ] B →ₗ[ℂ] E} {Cp : A → B → E'}
    (h : CrossGram (fun a b => C a b) Cp)
    (hRank : CompressedLocalRankBound C)
    (hSegre : ProductFreeDimensionBound C)
    (d : ℕ) (hd : Module.finrank ℂ E = Module.finrank ℂ B + d)
    (U H : Submodule ℂ A) (hUH : IsCompl U H)
    (hp : 2 ≤ Module.finrank ℂ H)
    (hV : 0 < Module.finrank ℂ (zeroFiber C U))
    (hmax : ∀ b : B, b ≠ 0 → Module.finrank ℂ (LinearMap.ker (C.flip b)) ≤ Module.finrank ℂ U) :
    CompressionStep (Module.finrank ℂ A) d (Module.finrank ℂ U) (surplus C U) := by
  have hFree (a : A) (ha : a ∈ H) (ha0 : a ≠ 0)
      (b : B) (hb : b ∈ zeroFiber C U) (hb0 : b ≠ 0) : C a b ≠ 0 :=
    maximal_fiber_no_product_zero C U H hUH.disjoint hmax ha ha0 hb hb0
  have budget := rectangle_rank_budget h hRank U H d hd (hSegre H (zeroFiber C U) (by omega) hV hFree)
  have compl := Submodule.finrank_add_eq_of_isCompl hUH
  unfold CompressionStep
  omega

/-- This is the arithmetic transfer from a single shrinking summand to
an additive surplus when every other summand is nonincreasing. -/
theorem core_step_transfer {m m' e e' rest rest' : ℕ}
    (h : CompressionStep m e m' e') (hrest : rest' ≤ rest) :
    CompressionStep m (e + rest) m' (e' + rest') := by
  unfold CompressionStep at *
  omega

end
#print axioms maximal_rectangle_compressionStep
#print axioms core_step_transfer
end PPTRank
