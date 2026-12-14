import Suite.PPTV24ProbeTensorChannel
import Suite.PPTV15SeparablePostcompose
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B C R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype R]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq R]

theorem probe_channel_amplified_nuclear_contract (G : Matrix B B ℂ→ₗ[ℂ]Matrix C C ℂ)
    (pg : (PPTChoi.choi G).PosSemidef) (tg : ∀ X,(G X).trace=X.trace)
    (X : Matrix (R×B) (R×B) ℂ) :
    nuclearSize (amplifyChannel G X)≤nuclearSize X := by
  apply le_nuclearSize
  intro D
  exact (nuclearSize_le_cost (channelAmplifiedDecomposition G D pg)).trans
    (channelAmplifiedDecomposition_cost G D pg tg)

theorem probe_amplify_comp (G : Matrix B B ℂ→ₗ[ℂ]Matrix C C ℂ)
    (H : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (X : Matrix (R×A) (R×A) ℂ) :
    amplifyChannel (G.comp H) X=amplifyChannel G (amplifyChannel H X) := by
  ext i j
  rfl

theorem probe_projective_diamond_postcompose (G : Matrix B B ℂ→ₗ[ℂ]Matrix C C ℂ)
    (H : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (pg : (PPTChoi.choi G).PosSemidef) (tg : ∀ X,(G X).trace=X.trace) (δ : ℝ) :
    ProjectiveDiamondLE H δ → ProjectiveDiamondLE (G.comp H) δ := by
  intro h R f d X
  letI := f
  letI := d
  rw [probe_amplify_comp]
  exact (probe_channel_amplified_nuclear_contract G pg tg _).trans (h R f d X)

theorem probe_comp_sub (G : Matrix B B ℂ→ₗ[ℂ]Matrix C C ℂ)
    (H F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) :
    G.comp (H-F)=G.comp H-G.comp F := by
  ext X i j
  simp

theorem probe_EB_postcompose (G : Matrix B B ℂ→ₗ[ℂ]Matrix C C ℂ)
    (H : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (pg : (PPTChoi.choi G).PosSemidef) (ph : productSeparable (PPTChoi.choi H)) :
    productSeparable (PPTChoi.choi (G.comp H)) := by
  rw [entryContract_from_Choi]
  exact productSeparable_entryContract_right _ _ ph pg

#print axioms probe_projective_diamond_postcompose
end
end LeanSuite.PPTSlot
