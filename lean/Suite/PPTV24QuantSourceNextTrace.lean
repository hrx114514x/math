import Suite.PPTV24QuantSourcePositiveTrace
import Suite.PPTV24QuantSourceFilledCost
import Suite.PPTV24QuantSourceNextOperator
import Suite.PPTV24QuantPairFormNearOne
import Suite.PPTV15TensorMarginal
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
set_option maxHeartbeats 2400000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "Y" => (QuantSlot k→B)
local notation "X" => QuantTestAssignment P k
local notation "F" => QuantSourceFilled P k s
local notation "C" => QuantSourceChoice P k s

theorem quant_source_L_marginal_trace_bound (R : Matrix (D×Y) (D×Y) ℂ)
    (pR : (marginalL R).PosSemidef) (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i)
    (ord : X→ℕ) (J : ℝ) (j0 : 0≤J)
    (hf : ∀ w : F,(form (marginalL R) (quantSourceFilledVec x u w) (quantSourceFilledVec x u w)).re≤J) :
    (entryContract (quantSourceL x u ord) R).trace.re≤(Fintype.card L:ℝ)*J := by
  classical
  have rr (w : C) : star (quantSourceSingleVec x u w)=quantSourceSingleVec x u w :=
    funext (quant_source_single_vec_reality x u xr ur w)
  rw [quant_source_literal_L_trace_diagonal_only,Complex.re_sum]
  apply quant_source_const_bound_finite_sum
  intro l
  split_ifs
  · let U := marginalL R
    let u₁ := quantSourceSingleVec x u (l.1,quantFirstChoice l.2)
    let u₂ := quantSourceSingleVec x u (l.1,quantSecondChoice l.2)
    rw [rr,rr]
    change ((form U u₁ u₂+form U u₂ u₁)/2).re≤J
    have f₁ : (form U u₁ u₁).re≤J := hf (.inl (l.1,quantFirstChoice l.2))
    have f₂ : (form U u₂ u₂).re≤J := hf (.inl (l.1,quantSecondChoice l.2))
    have h (v w : D→ℂ) (a : (form U v v).re≤J) (b : (form U w w).re≤J) : ‖form U v w‖≤J := by
      refine (quantitative_form_Cauchy U pR v w).trans ?_
      exact (mul_le_mul (Real.sqrt_le_sqrt a) (Real.sqrt_le_sqrt b)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt j0)
    have hb : ‖(form U u₁ u₂+form U u₂ u₁)/2‖≤J := by
      rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact (norm_add_le _ _).trans (by linarith only [h u₁ u₂ f₁ f₂,h u₂ u₁ f₂ f₁])
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hb)
  · simpa using j0

theorem quant_source_next_trace_actual_budget
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i)
    (ord : X→ℕ) (R : Matrix (A×B) (A×B) ℂ) (pR : R.PosSemidef)
    (a : ℕ) (t c K e : ℝ) (ht : 0<t) (hc : 0≤c)
    (K1 : 1≤K) (e0 : 0≤e) (e1 : e≤1)
    (ax : (form (marginalL R) x x).re≤1)
    (err : ∀ p,(form (marginalL R) (quantTestDefect x u p) (quantTestDefect x u p)).re≤e)
    (arb : ∀ p j,(form (marginalL R) (u p j) (u p j)).re≤K) :
    (quantSourceNextOperator x u ord a t c R).trace.re≤
    (Fintype.card L:ℝ)*K^2+
    t^(18*a)*((Fintype.card F:ℝ)*(Fintype.card L:ℝ)*K^2)+
    (c/t^(18*a))*((Fintype.card F:ℝ)*(Fintype.card L:ℝ)^2*(2*K^2)+
      (Fintype.card C:ℝ)*(Fintype.card L:ℝ)*(Fintype.card X:ℝ)*4*(K*e^k)) := by
  classical
  let W := marginalL R
  let T := partyTensorPower (fun _ : QuantSlot k=>R)
  have wt : marginalL T=tensorProductMatrix (fun _ : QuantSlot k=>W) := partyTensor_marginal _
  have wP := LeanSuite.GlueV10.marginalL_psd pR
  have tP := LeanSuite.GlueV10.marginalL_psd (partyTensorPower_pos (fun _ : QuantSlot k=>R) (fun _=>pR))
  have aff (w : F) : (form (marginalL T) (quantSourceFilledVec x u w) (quantSourceFilledVec x u w)).re≤K^2 := by
    rw [wt]
    exact quant_source_filled_squared_cost_actual W wP x u e K e1 K1 ax err arb w
  have afe (w : C) (q : X) (g : QuantGroup) (hn : w.2.1≠g) :
      (form (marginalL T) (quantSourceDefectVec x u w q g) (quantSourceDefectVec x u w q g)).re≤K*e^k := by
    rw [wt]
    exact quant_source_defect_squared_cost_actual W wP x u e K e0 e1 K1 ax err arb w q g hn
  have pl := quant_source_L_marginal_trace_bound T tP x u xr ur ord (K^2) (sq_nonneg _) aff
  obtain ⟨pu,pd,pe⟩ := quant_source_literal_positive_arrays_trace_bounds x u xr ur T (K^2) (K*e^k)
    (sq_nonneg _) (mul_nonneg (zero_le_one.trans K1) (pow_nonneg e0 _)) aff afe
  unfold quantSourceNextOperator quantSourceCompletion quantSourceCompleted
  change (entryContract _ T).trace.re≤_
  simp only [quant_source_entryContract_add_left,entryContract_smul_left_actual,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact add_le_add (add_le_add pl (mul_le_mul_of_nonneg_left pu (pow_nonneg ht.le _)))
    (mul_le_mul_of_nonneg_left (add_le_add pd pe) (div_nonneg hc (pow_nonneg ht.le _)))

#print axioms quant_source_next_trace_actual_budget
end
end LeanSuite.PPTSlot

