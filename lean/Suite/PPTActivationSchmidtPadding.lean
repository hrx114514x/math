import Suite.PPTActivationSchmidtRank
import Suite.PPTActivationComplexChain
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationEncoding (sumPairPadding)
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 3200000
variable {A B D E : Type}
  [Fintype A] [Fintype B] [Fintype D] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E] [Nonempty A] [Nonempty B]

theorem rectangular_submatrix_rank_mono {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (M : Matrix A B ℂ) (a : C→A) (b : D→B) :
    (M.submatrix a b).rank≤M.rank := by
  let res : (A→ℂ)→ₗ[ℂ](C→ℂ) := LinearMap.funLeft ℂ ℂ a
  let P := Submodule.span ℂ (Set.range M.col)
  have incl : Submodule.span ℂ (Set.range (M.submatrix a b).col) ≤ P.map res := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.mem_map.mpr ⟨M.col (b j),Submodule.subset_span ⟨b j,rfl⟩,rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le _ _)

theorem schmidt_positive_restrict_left_blocks
    (k : ℕ) (W : Matrix ((A⊕D)×(B⊕E)) ((A⊕D)×(B⊕E)) ℂ)
    (h : SchmidtPositiveCone k W) :
    SchmidtPositiveCone k (W.submatrix (fun p : A×B=>(Sum.inl p.1,Sum.inl p.2))
      (fun p : A×B=>(Sum.inl p.1,Sum.inl p.2))) := by
  obtain ⟨n,v,vs,rfl⟩ := h
  let w (i : Fin n) (p : A×B) := v i (Sum.inl p.1,Sum.inl p.2)
  refine ⟨n,w,fun i=>?_,?_⟩
  · apply actual_rank_le_gives_Schmidt_atom
    exact (rectangular_submatrix_rank_mono (coefficientMatrix (v i)) Sum.inl Sum.inl).trans
      (Schmidt_atom_gives_actual_rank_le _ _ (vs i))
  · ext p q
    simp only [Matrix.submatrix_apply,Matrix.sum_apply,pairOuter,w]

theorem not_Dk_preserved_under_padding
    (k : ℕ) (R : Matrix (A×B) (A×B) ℂ) (h : ¬SchmidtPartiallyTransposedCone k R) :
    ¬SchmidtPartiallyTransposedCone k (sumPairPadding (D:=D) (E:=E) R) := by
  rintro ⟨X,Y,x,y,e⟩
  apply h
  let em (p : A×B) : (A⊕D)×(B⊕E) := (Sum.inl p.1,Sum.inl p.2)
  refine ⟨X.submatrix em em,Y.submatrix em em,schmidt_positive_restrict_left_blocks k X x,
    schmidt_positive_restrict_left_blocks k Y y,?_⟩
  ext p q
  have elem := congrFun (congrFun e (em p)) (em q)
  exact elem

theorem padded_chain_same_length (n : ℕ) (R : Matrix (A×B) (A×B) ℂ)
    (h : ActivationComplexPPTChain n A B R) :
    ActivationComplexPPTChain n (A⊕D) (B⊕E) (sumPairPadding R) := by
  rw [PPTActivationEncoding.naimark_both_absorb_actual]
  exact activation_chain_post_absorb (activation_chain_pre_absorb h _ PPTActivationEncoding.naimark_pre_psd)
    _ PPTActivationEncoding.naimark_post_psd

#print axioms not_Dk_preserved_under_padding
#print axioms padded_chain_same_length
end
end PPTActivationSchmidt
