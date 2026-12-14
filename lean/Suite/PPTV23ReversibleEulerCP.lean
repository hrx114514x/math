import Suite.PPTV23SymmetricJumpGenerator
import Suite.PPTV23EulerCoherencePSD

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix V V ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ
local notation "J" => PPTChoi.choi

def coherentEuler (q : I→I→ℝ) (h D : ℝ) : E where
  toFun X := fun p r => eulerCoherence (sourceExitRate q) h D p.1 r.1*X p r
  map_add' X Y := by ext p r; exact mul_add _ _ _
  map_smul' c X := by ext p r; change _*(c*X p r)=c*(_*X p r); ring

def coherentEmbed : Matrix (V×V) I ℂ :=
  fun p i => if p.1=p.2 ∧ p.1.1=i then 1 else 0

theorem coherentEuler_choi (q : I→I→ℝ) (h D : ℝ) :
    J (coherentEuler (A:=A) q h D)=(coherentEmbed : Matrix (V×V) I ℂ)*
      eulerCoherence (sourceExitRate q) h D*coherentEmbedᴴ := by
  ext p r
  change eulerCoherence (sourceExitRate q) h D p.2.1 r.2.1 *
    (if p.1=p.2 ∧ r.1=r.2 then 1 else 0)=_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,coherentEmbed]
  by_cases ep : p.1=p.2
  · by_cases er : r.1=r.2
    · simp only [ep,er,true_and,if_true,mul_one,apply_ite (star:ℂ→ℂ),star_one,star_zero]
      rw [Finset.sum_eq_single r.2.1]
      · simp only [if_true,mul_one]
        rw [Finset.sum_eq_single p.2.1]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
        · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    · simp [ep,er]
  · simp [ep]

theorem sourceBlockDephase_entry (X : M) (p r : V) :
    sourceBlockDephase X p r=if p.1=r.1 then X p r else 0 := by
  rcases p with ⟨i,a⟩
  rcases r with ⟨j,b⟩
  by_cases e : i=j
  · subst j
    simp only [sourceBlockDephase,assembledBlockLinearMap,LinearMap.coe_mk,AddHom.coe_mk,
      assembledBlockChannel,Matrix.of_apply,dif_pos trivial,if_true]
    rw [Finset.sum_eq_single i]
    · simp [diagonalMatrixBlock]
    · intro k _ hk; simp [hk]
    · simp
  · simp [sourceBlockDephase,assembledBlockLinearMap,assembledBlockChannel,e]

theorem exact_reversible_Euler_decompose (q : I→I→ℝ) (G : I→I→Local) (D h : ℝ) :
    (LinearMap.id:E)+(h:ℂ)•reversibleJumpGenerator q G D =
      coherentEuler q h D+(h:ℂ)•sourceWeightedJumps q G := by
  apply LinearMap.ext
  intro X
  ext p r
  simp only [reversibleJumpGenerator,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,
    sourceBlockDephase_entry,coherentEuler,sourceLoss,LinearMap.coe_mk,AddHom.coe_mk,eulerCoherence]
  by_cases e : p.1=r.1 <;> push_cast <;> simp only [e,if_true,if_false,Complex.ofReal_mul,Complex.ofReal_zero] <;> ring

theorem actual_reversible_Euler_CP (q : I→I→ℝ) (G : I→I→Local) (D h : ℝ)
    (q0 : ∀ i j,0≤q i j) (hp : ∀ i j,(J (G i j)).PosSemidef)
    (h0 : 0≤h) (big : (∑ i,(sourceExitRate q i)^2)/2≤D) (small : h*(D+1/2)≤1) :
    (J ((LinearMap.id:E)+(h:ℂ)•reversibleJumpGenerator q G D)).PosSemidef := by
  rw [exact_reversible_Euler_decompose,choi_add_linear,choi_smul_linear,coherentEuler_choi]
  have Co := eulerCoherence_psd (sourceExitRate q) h D h0 big small
  apply Matrix.PosSemidef.add (Co.mul_mul_conjTranspose_same _)
  apply LeanSuite.GlueV10.real_smul_psd _ h0
  apply assembled_choi_psd
  intro i j
  rw [choi_smul_linear]
  exact LeanSuite.GlueV10.real_smul_psd _ (q0 i j) (hp i j)

#print axioms actual_reversible_Euler_CP
end
end LeanSuite.PPTSlot
