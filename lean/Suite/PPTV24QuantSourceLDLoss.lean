import Suite.PPTV24QuantSourceLReindex
import Suite.PPTV24QuantCrossError
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
set_option maxHeartbeats 1900000
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "O" => (Fin k×Fin s)

theorem quant_source_diagonal_test_loss (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (z : L×D→ℂ) (q : X) :
    let A₀ := Real.sqrt (form (quantSourceU x u) z z).re
    let B₀ := Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re
    let n : ℝ := Fintype.card O
    let S₀ := quantGroupEval x u z q (0:QuantGroup)
    (S₀*star S₀).re-(2*n^2+n*(3*n^2+2*n))*A₀*B₀≤quantSourceDiagByTest x u z q := by
  dsimp only
  let A₀ := Real.sqrt (form (quantSourceU x u) z z).re
  let B₀ := Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re
  let m : ℝ := Fintype.card O
  let S₀ := quantGroupEval x u z q (0:QuantGroup)
  let S₁ := quantGroupEval x u z q (1:QuantGroup)
  let u₀ (i : O) := (q,((0:QuantGroup),i))
  let u₁ (j : O) := (q,((1:QuantGroup),j))
  let l (i j : O) := quantSourcePairLabel q (u₀ i).2 (u₁ j).2 (by change (0:QuantGroup) ≠ 1; decide)
  let F (i j : O) := quantSourceEval z (l i j) (quantSourceSingleVec x u (u₀ i))
  let G (i j : O) := quantSourceEval z (l i j) (quantSourceSingleVec x u (u₁ j))
  let f (i : O) := quantSourceEval z (quantSourceRepresentative (u₀ i)) (quantSourceSingleVec x u (u₀ i))
  let g (j : O) := quantSourceEval z (quantSourceRepresentative (u₁ j)) (quantSourceSingleVec x u (u₁ j))
  have aN : 0≤A₀ := Real.sqrt_nonneg _
  have bN : 0≤B₀ := Real.sqrt_nonneg _
  have fA (i : O) : ‖f i‖≤A₀ := quant_source_U_controls_any_carried_evaluation x u z (.inl (u₀ i)) _
    (quant_source_representative_carries _)
  have gA (i j : O) : ‖G i j‖≤A₀ := quant_source_U_controls_any_carried_evaluation x u z (.inl (u₁ j)) _
    (quant_source_pair_label_carries _ _ _ (by change (0:QuantGroup) ≠ 1; decide)).2
  have fB (i j : O) : ‖F i j-f i‖≤B₀ :=
    quant_source_D0_controls_any_same_test_switch x u z (.inl (u₀ i)) _ _
      ⟨(quant_source_representative_carries (u₀ i)).1.symm,
        (quant_source_pair_label_carries _ _ _ (by change (0:QuantGroup) ≠ 1; decide)).1,
        quant_source_representative_carries _⟩
  have gB (i j : O) : ‖G i j-g j‖≤B₀ :=
    quant_source_D0_controls_any_same_test_switch x u z (.inl (u₁ j)) _ _
      ⟨(quant_source_representative_carries (u₁ j)).1.symm,
        (quant_source_pair_label_carries _ _ _ (by change (0:QuantGroup) ≠ 1; decide)).2,
        quant_source_representative_carries _⟩
  have each (p : O×O) : ‖F p.1 p.2*star (G p.1 p.2)-f p.1*star (g p.2)‖≤2*A₀*B₀ :=
    quantitative_no_square_product_error _ _ _ _ _ _ aN bN (fA p.1) (gA p.1 p.2) (fB p.1 p.2) (gB p.1 p.2)
  have E := slot_norm_sum_cap _ _ each
  rw [Fintype.sum_prod_type] at E
  simp only [Finset.sum_sub_distrib] at E
  simp only [Fintype.card_prod,Nat.cast_mul] at E
  change ‖(∑ i,∑ j,F i j*star (G i j))-(∑ i,∑ j,f i*star (g j))‖≤_ at E
  have factor : (∑ i,∑ j,f i*star (g j))=S₀*star S₁ := by
    change (∑ i,∑ j,f i*star (g j))=(∑ i,f i)*star (∑ j,g j)
    rw [star_sum,Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [factor] at E
  have between : ‖S₀*star S₁-S₀*star S₀‖≤
      (m*(3*m^2+2*m))*A₀*B₀ := by
    rw [←mul_sub,←star_sub,norm_mul,norm_star,norm_sub_rev]
    have h1 : ‖S₀‖≤m*A₀ := quant_source_group_sum_U_bound x u z q 0
    have h2 : ‖S₀-S₁‖≤(3*m^2+2*m)*B₀ := quant_source_actual_group_alignment x u z q 0 1
    have le := mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by dsimp [m]; positivity) aN)
    exact le.trans_eq (by ring)
  have H : ‖(∑ i,∑ j,F i j*star (G i j))-S₀*star S₀‖≤
      (2*m^2+m*(3*m^2+2*m))*A₀*B₀ := by
    have hEq : (∑ i,∑ j,F i j*star (G i j))-S₀*star S₀=
        ((∑ i,∑ j,F i j*star (G i j))-S₀*star S₁)+(S₀*star S₁-S₀*star S₀) := by ring
    rw [hEq]
    have e' : ‖(∑ i,∑ j,F i j*star (G i j))-S₀*star S₁‖≤m*m*(2*A₀*B₀) := by simpa [m,Fintype.card_prod,Nat.cast_mul] using E
    exact (norm_add_le _ _).trans (by nlinarith only [e',between])
  have form : (∑ i,∑ j,F i j*star (G i j)).re=quantSourceDiagByTest x u z q := by
    simp only [Complex.re_sum]
    rfl
  have re := Complex.abs_re_le_norm ((∑ i,∑ j,F i j*star (G i j))-S₀*star S₀)
  rw [Complex.sub_re,form] at re
  change (S₀*star S₀).re-(2*m^2+m*(3*m^2+2*m))*A₀*B₀≤_
  linarith only [(abs_le.mp (re.trans H)).1]

#print axioms quant_source_diagonal_test_loss
end
end LeanSuite.PPTSlot

