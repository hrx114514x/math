import Suite.PPTV15DependentBlockPowers
import Suite.PPTV22PrepareSeparable

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "Ch" => M →ₗ[ℂ] M
local notation "d" => (Fintype.card A:ℂ)

def depolarizeMap : Ch := d⁻¹ • prepareMap (1:M) (1:M)

theorem depolarizeMap_apply (X : M) :
    depolarizeMap X=(d⁻¹ * X.trace) • (1:M) := by
  simp [depolarizeMap,prepareMap,smul_smul]

theorem depolarizeMap_choi :
    PPTChoi.choi (depolarizeMap : Ch)=d⁻¹ • (1:Matrix (A×A) (A×A) ℂ) := by
  ext p q
  change (d⁻¹ • prepareMap (1:M) (1:M) (Matrix.stdBasisMatrix p.1 q.1 1)) p.2 q.2=_
  rw [Matrix.smul_apply]
  change d⁻¹ * (PPTChoi.choi (prepareMap (1:M) (1:M))) p q=_
  rw [prepareMap_choi,Matrix.transpose_one,Matrix.one_kronecker_one]
  rfl

theorem depolarize_absorbs (G : Ch) (ht : ∀ X, (G X).trace=X.trace) :
    (depolarizeMap : Ch).comp G=depolarizeMap := by
  ext X
  simp [depolarizeMap_apply,ht]

theorem depolarize_absorbed (G : Ch) (hu : G 1=1) :
    G.comp (depolarizeMap : Ch)=depolarizeMap := by
  apply LinearMap.ext
  intro X
  simp [depolarizeMap_apply,hu]

theorem depolarize_idempotent : (depolarizeMap : Ch).comp depolarizeMap=depolarizeMap := by
  by_cases h : d=0
  · simp [depolarizeMap,h]
  · apply depolarize_absorbed
    simp [depolarizeMap_apply,h,Matrix.trace_one]

theorem depolarize_mix_powers (G : Ch) (t : ℂ)
    (ht : ∀ X, (G X).trace=X.trace) (hu : G 1=1) (n : ℕ) :
    iterPositive (t•G+(1-t)•depolarizeMap) n=
      t^(n+1)•iterPositive G n+(1-t^(n+1))•depolarizeMap := by
  have ha (n : ℕ) : (depolarizeMap : Ch).comp (iterPositive G n)=depolarizeMap := by
    induction n with
    | zero => exact depolarize_absorbs G ht
    | succ n ih => rw [iterPositive,← LinearMap.comp_assoc,depolarize_absorbs G ht,ih]
  induction n with
  | zero => simp [iterPositive]
  | succ n ih =>
    rw [iterPositive,ih]
    have e := depolarize_absorbed G hu
    have hD := (depolarize_idempotent : (depolarizeMap : Ch).comp depolarizeMap=_)
    simp only [LinearMap.add_comp,LinearMap.comp_add,LinearMap.smul_comp,LinearMap.comp_smul,ha,e,hD,smul_smul]
    simp only [smul_add,smul_smul,iterPositive]
    rw [pow_succ]
    have e1 : (t^(n+1)*t) • G.comp (iterPositive G n) =
        (t^(n+1)*t) • G.comp (iterPositive G n) := rfl
    module

#print axioms depolarize_mix_powers
end
end LeanSuite.PPTSlot
