import Suite.PPTV15TensorMarginal

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R]
local notation "form" => LeanSuite.GlueV10.form

/-- The actual old-operator marginal cost of a simple spanning word
with at most two exceptional slots. The order t⁻² is independent of
the number of tensor slots. -/
theorem two_slot_marginal_cost
    (X : R→Matrix (A×B) (A×B) ℂ) (v : R→A→ℂ)
    (S : Finset R) (hS : S.card≤2) (C t : ℝ) (hC : 1≤C) (ht : 0<t) (ht1 : t≤1)
    (hn : ∀ r, 0≤form (bobMarginal (X r)) (v r) (v r))
    (ho : ∀ r, r∉S → form (bobMarginal (X r)) (v r) (v r)=1)
    (hb : ∀ r∈S, (form (bobMarginal (X r)) (v r) (v r)).re ≤ C/t) :
    (form (bobMarginal (partyTensorPower X)) (tensorProductVec v) (tensorProductVec v)).re ≤ (C/t)^2 := by
  rw [partyTensor_marginal_form]
  have e (r : R) : ((form (bobMarginal (X r)) (v r) (v r)).re:ℂ) =
      form (bobMarginal (X r)) (v r) (v r) := by
    apply Complex.ext <;> simp [(Complex.nonneg_iff.mp (hn r)).2]
  conv_lhs =>
    arg 1
    arg 2
    intro r
    rw [← e r]
  rw [← Complex.ofReal_prod,Complex.ofReal_re]
  have h := Finset.prod_subset (f := fun r => (form (bobMarginal (X r)) (v r) (v r)).re) (Finset.subset_univ S)
    (fun r _ hr => by change (form (bobMarginal (X r)) (v r) (v r)).re=1; rw [ho r hr,Complex.one_re])
  rw [← h]
  have hCt : 1≤C/t := (le_div_iff₀ ht).mpr (by simpa using ht1.trans hC)
  calc
    _ ≤ ∏ _r∈S, C/t := Finset.prod_le_prod
      (fun r _ => (Complex.nonneg_iff.mp (hn r)).1) hb
    _ = (C/t)^S.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ hCt hS

#print axioms two_slot_marginal_cost
end
end LeanSuite.PPTSlot
