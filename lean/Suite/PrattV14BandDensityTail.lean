import Suite.PrattV14ElementarySymmetricBound
import Mathlib.Analysis.SpecificLimits.Normed

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

variable {α : Type*} [DecidableEq α]

theorem finiteESymm_nonneg (S : Finset α) (w : α→ℝ) (hw : ∀ x∈S,0≤w x) (k : ℕ) :
    0≤finiteESymm S w k :=
  Finset.sum_nonneg (fun U hU => Finset.prod_nonneg (fun x hx => hw x ((Finset.mem_powersetCard.mp hU).1 hx)))

theorem bandDensity_eq_full_esymm (S : Finset α) (w : α→ℝ) :
    (∏ x∈S,(1-w x)) = ∑ j∈Finset.range (S.card+1),(-1:ℝ)^j*finiteESymm S w j := by
  rw [show (∏ x∈S,(1-w x))=∏ x∈S,(1+(-w x)) from by simp [sub_eq_add_neg]]
  rw [Finset.prod_one_add,Finset.powerset_card_disjiUnion,Finset.sum_disjiUnion]
  apply Finset.sum_congr rfl
  intro j _
  rw [finiteESymm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  have HU := (Finset.mem_powersetCard.mp hU).2
  calc
    _ = ∏ x∈U,((-1:ℝ)*w x) := by simp
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,HU]

def truncatedBandDensity (S : Finset α) (w : α→ℝ) (K : ℕ) : ℝ :=
  ∑ j∈(Finset.range (S.card+1)).filter (fun j=>j≤K),(-1:ℝ)^j*finiteESymm S w j

/-- For the model band density, the omitted alternating mass is at
    most a genuine (nonnegative) factorial tail in total residue mass.
    This is a uniform finite estimate before numerical Mertens bounds. -/
theorem truncatedBandDensity_error (S : Finset α) (w : α→ℝ) (K : ℕ)
    (hw : ∀ x∈S,0≤w x) :
    |truncatedBandDensity S w K - ∏ x∈S,(1-w x)| ≤
      ∑ j∈(Finset.range (S.card+1)).filter (fun j=>¬j≤K),
        (∑ x∈S,w x)^j/(j.factorial:ℝ) := by
  rw [bandDensity_eq_full_esymm]
  have HS := Finset.sum_filter_add_sum_filter_not (Finset.range (S.card+1))
    (fun j=>j≤K) (fun j=> (-1:ℝ)^j*finiteESymm S w j)
  rw [← HS,truncatedBandDensity]
  have HE (a b : ℝ) : |a-(a+b)|=|b| := by
    rw [show a-(a+b)= -b by ring,abs_neg]
  rw [HE]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (finiteESymm_nonneg S w hw j)]
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos j)).mpr
  rw [mul_comm]
  exact finiteESymm_factorial_le_pow S w hw j

#print axioms bandDensity_eq_full_esymm
#print axioms truncatedBandDensity_error
end
end Pratt
