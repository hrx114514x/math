import Suite.RankV10LiteralFullAmbient
import Suite.RankV10AmbientBothFirstBlocksAssembly
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 4700000
/-- Actual source companion Theorem: after an invertible first-side splitting, the old 3×n first block is orthogonal to a true complementary first block in both Gram representations. -/
theorem literal_three_by_n_product_free_ambient_first_block_orthogonality
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (O : Submodule ℂ A) (Q : Submodule ℂ B) [Nontrivial Q] (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (C₀ : O→ₗ[ℂ] Q→ₗ[ℂ] S) (Cp₀ : O→ₛₗ[starRingEnd ℂ] Q→ₗ[ℂ] Sp)
    (hOld : ∀ (a : O) (b : Q),(C₀ a b:E)=C a b ∧ (Cp₀ a b:E')=Cp a b)
    (hA : Module.finrank ℂ O=3)
    (fullA : ∀ a,(∀ b,C₀ a b=0)→a=0)
    (fullB : ∀ b,(∀ a,C₀ a b=0)→b=0)
    (d : Basis (Fin 3) ℂ O) (e : Basis (Fin (Module.finrank ℂ Q)) ℂ Q)
    (hSpanC : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => C₀ (d p.1) (e p.2)))=⊤)
    (hSpanCp : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => Cp₀ (d p.1) (e p.2)))=⊤)
    (M : Matrix (Fin 3×Fin (Module.finrank ℂ Q)) (Fin 3×Fin (Module.finrank ℂ Q)) ℂ)
    (hM : M=actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ Q) => C₀ (d p.1) (e p.2)))
    (hRank : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Module.finrank ℂ Q+1)
    (free : ∀ a : Fin 3→ℂ,∀ b : Fin (Module.finrank ℂ Q)→ℂ,
      (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)≠0 →
      (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)∉LinearMap.range M.mulVecLin)
    :
    ∃ H : Submodule ℂ A, IsCompl O H ∧
      (∀ (a : O) (h : H) (v w : Q),⟪C a v,C h w⟫_ℂ=0) ∧
      (∀ (a : O) (h : H) (v w : Q),⟪Cp a v,Cp h w⟫_ℂ=0) := by
  classical
  obtain ⟨H,hH⟩ := Submodule.exists_isCompl O
  let f := Module.finBasis ℂ H
  have hc i := literal_three_by_n_product_free_ambient_one_sided_rigidity C Cp g O Q S Sp
    C₀ Cp₀ hOld hA fullA fullB d e hSpanC hSpanCp M hM hRank free (f i)
  obtain ⟨T,hT,ht⟩ := basis_common_corrections_assemble_both_projected_gram_blocks O H hH f Q S Sp C Cp hc
  refine ⟨T,hT,?_,?_⟩
  · intro a h v w
    have H := Submodule.orthogonalProjection_eq_zero_iff.mp (ht h w).1
    exact (Submodule.mem_orthogonal _ _).mp H _
      ((hOld a v).1 ▸ (C₀ a v).2)
  · intro a h v w
    have H := Submodule.orthogonalProjection_eq_zero_iff.mp (ht h w).2
    exact (Submodule.mem_orthogonal _ _).mp H _
      ((hOld a v).2 ▸ (Cp₀ a v).2)
#print axioms literal_three_by_n_product_free_ambient_first_block_orthogonality
end PPTRank

