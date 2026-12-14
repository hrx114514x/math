import Suite.GlueV11Conic
import Suite.GlueV11Seed
import Suite.GlueV11Principal

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "P₀" => commonProjector

theorem rank_smul_ne_zero {c : ℂ} (hc : c ≠ 0) (X : M₀) : (c • X).rank = X.rank := by
  rw [rank_as_range,rank_as_range,ran_smul_of_ne_zero hc]

theorem marginalL_smul (c : ℂ) (X : M₀) : marginalL (c • X) = c • marginalL X := by
  ext a a'
  simp only [marginalL,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem marginalR_smul (c : ℂ) (X : M₀) : marginalR (c • X) = c • marginalR X := by
  ext b b'
  simp only [marginalR,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem fullLocal_smul {c : ℂ} (hc : c ≠ 0) {X : M₀} {i : Bool}
    (h : fullLocal X i) : fullLocal (c • X) i := by
  constructor
  · intro v hv a ha
    rw [marginalL_smul, Matrix.smul_mulVec_assoc] at hv
    exact h.1 _ ((smul_eq_zero.mp hv).resolve_left hc) _ ha
  · intro v hv b hb
    rw [marginalR_smul, Matrix.smul_mulVec_assoc] at hv
    exact h.2 _ ((smul_eq_zero.mp hv).resolve_left hc) _ hb

/-- Raw input after placing the local product lines on the coordinate
origin. No support-rigidity/no-matched/normalization input is required:
all follow from genuine cone extremality, rank, and the common product. -/
theorem actual_coordinate_gluing {X₁ X₂ : M₀}
    (h₁ : X₁.PosSemidef) (h₁t : (aft X₁).PosSemidef) (h₂ : X₂.PosSemidef) (h₂t : (aft X₂).PosSemidef)
    (c₁ : matRect false X₁) (c₂ : matRect true X₂)
    (e₁ : coneExtreme X₁) (e₂ : coneExtreme X₂)
    (p₁ : pVec ∈ ran X₁) (p₂ : pVec ∈ ran X₂)
    (r₁ : 1 < X₁.rank) (r₂ : 1 < X₂.rank)
    (a₁ : (seedMarginalL false X₁).PosDef) (b₁ : (seedMarginalR false X₁).PosDef)
    (a₂ : (seedMarginalL true X₂).PosDef) (b₂ : (seedMarginalR true X₂).PosDef) :
    ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧
      let R : M₀ := (d₁:ℂ) • X₁ + (d₂:ℂ) • aft X₂ - P₀
      R.PosSemidef ∧ (aft R).PosSemidef ∧ R ≠ 0 ∧ coneExtreme R ∧
      R.rank = X₁.rank+(aft X₂).rank-1 ∧
      (aft R).rank = (aft X₁).rank+X₂.rank-1 ∧
      (marginalL R).rank = Fintype.card A₁ + Fintype.card A₂ + 1 ∧
      (marginalR R).rank = Fintype.card B₁ + Fintype.card B₂ + 1 := by
  have R₁ := rigid_of_coneExtreme h₁ h₁t e₁
  have R₂ := rigid_of_coneExtreme h₂ h₂t e₂
  obtain ⟨d₁,d₁p,N₁⟩ := exists_normalized_coordinate_seed h₁ h₁t c₁ p₁ R₁ r₁
  obtain ⟨d₂,d₂p,N₂⟩ := exists_normalized_coordinate_seed h₂ h₂t c₂ p₂ R₂ r₂
  have n₁ : (d₁:ℂ) ≠ 0 := by exact_mod_cast d₁p.ne'
  have n₂ : (d₂:ℂ) ≠ 0 := by exact_mod_cast d₂p.ne'
  have f₁ := fullLocal_smul n₁ (fullLocal_of_principal c₁ a₁ b₁)
  have f₂ := fullLocal_smul n₂ (fullLocal_of_principal c₂ a₂ b₂)
  obtain ⟨l₁,l₂⟩ := full_local_ranks_glued N₁ N₂ f₁ f₂
  obtain ⟨PSD,PSDpt,NE,rankR,rankRpt,extR⟩ := normalized_gluing N₁ N₂
  rw [aft_smul,rank_smul_ne_zero n₁,rank_smul_ne_zero n₂] at rankR
  rw [aft_smul,rank_smul_ne_zero n₁,rank_smul_ne_zero n₂] at rankRpt
  refine ⟨d₁,d₂,d₁p,d₂p,?_⟩
  dsimp
  have e : (d₁:ℂ) • X₁ + (d₂:ℂ) • aft X₂ - P₀ =
      glue ((d₁:ℂ) • X₁) ((d₂:ℂ) • X₂) := by rw [glue,aft_smul]
  rw [← e] at PSD PSDpt NE extR rankR rankRpt l₁ l₂
  exact ⟨PSD,PSDpt,NE,extR,rankR,rankRpt,l₁,l₂⟩

#print axioms actual_coordinate_gluing
end LeanSuite.GlueV10
