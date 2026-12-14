import Suite.FranklV22YZExteriorActualPhysicalMarkedEntropy

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Set FranklV22YZExteriorPrices FranklV22YZExteriorPosting FranklV22YZExteriorEntropyPoly

inductive MenuEntry where
| first | second | third | fourth
deriving DecidableEq, Fintype

def epsQ : MenuEntry→ℚ
  | .first=>0.020 | .second=>0.005 | .third=>0.034 | .fourth=>0.055

def capQ : MenuEntry→ℚ
  | .first=>0.9342 | .second=>0.9350 | .third=>0.9330 | .fourth=>0.9328

def orderN : MenuEntry→ℕ
  | .first=>8 | .second=>8 | .third=>3 | .fourth=>1

theorem original_menu_admissibility (M : MenuEntry) :
    (epsQ M:ℝ)<1 ∧ (0.925:ℝ)<1 ∧ (capQ M:ℝ)∈Ioo (0:ℝ) 1 ∧
    (1/2:ℝ)≤0.925 ∧ (0.925:ℝ)<capQ M ∧
    (1/2:ℝ)≤splitGivenUnion 0.925 (epsQ M) ∧
    splitGivenUnion 0.925 (epsQ M)<capQ M := by
  cases M <;> norm_num [epsQ,capQ,splitGivenUnion]

theorem literal_menu_price_cast (eps C : ℚ) (N : ℕ)
    (H : (rE eps:ℝ) < (C:ℝ)) :
    (price eps C N:ℝ) = ((D N+B N C)/8)*originalOverflowPrice eps 0.925 C := by
  unfold price originalOverflowPrice inverseSlope
  push_cast
  rw [B_cast]
  have rn : ((rE eps:ℚ):ℝ)=splitGivenUnion 0.925 (eps:ℝ) := by
    unfold rE splitGivenUnion
    push_cast
    norm_num
  rw [rn]
  have E : (C:ℝ) - splitGivenUnion 0.925 (eps:ℝ)≠0 := sub_ne_zero.mpr (ne_of_gt (by rwa [←rn]))
  have L : splitGivenUnion 0.925 (eps:ℝ)*(1-splitGivenUnion 0.925 (eps:ℝ))/
      ((C:ℝ)-splitGivenUnion 0.925 (eps:ℝ)) =
      2*(splitGivenUnion 0.925 (eps:ℝ)*(1-splitGivenUnion 0.925 (eps:ℝ))/
        (2*((C:ℝ)-splitGivenUnion 0.925 (eps:ℝ)))) := by
    field_simp [E]
    ring
  rw [L]
  unfold D
  push_cast
  norm_num
  ring

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.literal_menu_price_cast
