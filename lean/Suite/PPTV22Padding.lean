import Suite.PPTV22NoisyEndpoint
import Suite.PPTV22BlockSeparable
import Suite.PPTV22RationalFill

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "J" => PPTChoi.choi

def padTypes (K : Type) (r : ℕ) : Bool→Type
  | false => K
  | true => Fin r
instance padTypesFintype (r : ℕ) : ∀ b,Fintype (padTypes K r b)
  | false => ‹Fintype K›
  | true => inferInstanceAs (Fintype (Fin r))
instance padTypesDecidableEq (r : ℕ) : ∀ b,DecidableEq (padTypes K r b)
  | false => ‹DecidableEq K›
  | true => inferInstanceAs (DecidableEq (Fin r))
def padMaps (G : M→ₗ[ℂ]M) (r : ℕ) : DependentBlockMaps (padTypes K r)
  | false,false => G
  | true,true => depolarizeMap
  | _,_ => 0

theorem padMaps_power (G : M→ₗ[ℂ]M) (r n : ℕ) :
    dependentBlockPow (padTypes K r) (padMaps G r) n false false=iterPositive G n ∧
    dependentBlockPow (padTypes K r) (padMaps G r) n true true=
      iterPositive (depolarizeMap : Matrix (Fin r) (Fin r) ℂ→ₗ[ℂ]_) n ∧
    dependentBlockPow (padTypes K r) (padMaps G r) n false true=0 ∧
    dependentBlockPow (padTypes K r) (padMaps G r) n true false=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    refine ⟨?_,?_,?_,?_⟩ <;> simp [dependentBlockPow,Fintype.sum_bool,padMaps,a,b,c,d,iterPositive]

theorem depolarize_power_idem (r n : ℕ) :
    iterPositive (depolarizeMap : Matrix (Fin r) (Fin r) ℂ→ₗ[ℂ]_) n=depolarizeMap := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterPositive,ih,depolarize_idempotent]

theorem padMaps_power_EB (G : M→ₗ[ℂ]M) (r n : ℕ) (hr : 0<r)
    (he : productSeparable (J (iterPositive G n))) :
    productSeparable (J (iterPositive (assembledBlockLinearMap (padTypes K r) (padMaps G r)) n)) := by
  rw [assembled_positive_power]
  apply assembled_choi_separable_of_blocks
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨a,b,c,d⟩ := padMaps_power G r n
  intro i j
  cases i <;> cases j
  · rw [a]; exact he
  · rw [c]; exact productSeparable_zero
  · rw [d]; exact productSeparable_zero
  · rw [b,depolarize_power_idem]
    letI : Nonempty (padTypes K r true) := ‹Nonempty (Fin r)›
    exact depolarize_choi_separable

theorem padMaps_unital_tp (G : M→ₗ[ℂ]M) (r : ℕ) (hr : 0<r) (u : G 1=1)
    (t : ∀ X, (G X).trace=X.trace) :
    let G' := assembledBlockLinearMap (padTypes K r) (padMaps G r)
    G' 1=1 ∧ ∀ X, (G' X).trace=X.trace := by
  have r0 : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  constructor
  · apply assembledBlockChannel_unital
    intro j
    cases j
    · simpa only [Fintype.sum_bool,padMaps,zero_add,add_zero,LinearMap.zero_apply] using u
    · have b : depolarizeMap (1:Matrix (Fin r) (Fin r) ℂ) = 1 := by
        simp [depolarizeMap_apply,Matrix.trace_one,r0]
      simpa only [Fintype.sum_bool,padMaps,zero_add,add_zero,LinearMap.zero_apply] using b
  · apply assembledBlockChannel_tp
    intro i X
    cases i
    · simpa only [Fintype.sum_bool,padMaps,zero_add,add_zero,LinearMap.zero_apply,Matrix.trace_zero] using t X
    · have b : (depolarizeMap (X:Matrix (Fin r) (Fin r) ℂ) (A := Fin r)).trace = X.trace := by
        simp [depolarizeMap_apply,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,mul_assoc,mul_left_comm,r0]
      simpa only [Fintype.sum_bool,padMaps,zero_add,add_zero,LinearMap.zero_apply,Matrix.trace_zero] using b

theorem padded_card (r : ℕ) : Fintype.card (Σ i,padTypes K r i)=Fintype.card K+r := by
  simp [Fintype.card_sigma,Fintype.sum_bool,padTypes,Nat.add_comm]

#print axioms padMaps_power_EB
#print axioms padMaps_unital_tp
end
end LeanSuite.PPTSlot
