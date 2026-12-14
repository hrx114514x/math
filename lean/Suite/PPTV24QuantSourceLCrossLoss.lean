import Suite.PPTV24QuantSourceGroupBudget
import Suite.PPTV24QuantCrossError
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
set_option maxHeartbeats 2000000
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "O" => (Fin k×Fin s)

def quantSourceOneCross (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ)
    (p q : X) (g h j k' : QuantGroup) (L₀ L₁ : O→O→L) : ℂ :=
  ∑ i : O,∑ r : O,∑ a : O,∑ b : O,
    quantSourceEval z (L₀ i r) (quantSourceDoubleVec x u (p,(g,i)) (q,(j,a)))*
      star (quantSourceEval z (L₁ a b) (quantSourceDoubleVec x u (p,(h,r)) (q,(k',b))))

theorem quant_source_one_cross_norm_loss (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ)
    (p q : X) (g h j k' : QuantGroup) (gj : g≠j) (hk : h≠k')
    (L₀ L₁ : O→O→L)
    (car₀ : ∀ i r,quantSourceCarries (L₀ i r) (p,(g,i)))
    (car₁ : ∀ a b,quantSourceCarries (L₁ a b) (q,(k',b))) :
    let A₀ := Real.sqrt (form (quantSourceU x u) z z).re
    let B₀ := Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re
    let m : ℝ := Fintype.card O
    let S₀ := quantGroupEval x u z p (0:QuantGroup)
    let S₁ := quantGroupEval x u z q (0:QuantGroup)
    ‖quantSourceOneCross x u z p q g h j k' L₀ L₁-S₀*star S₁‖ ≤
      (2*m^4+m^3+m^2+2*m*(3*m^2+2*m))*A₀*B₀ := by
  dsimp only
  let A₀ := Real.sqrt (form (quantSourceU x u) z z).re
  let B₀ := Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re
  let m : ℝ := Fintype.card O
  let S₀ := quantGroupEval x u z p (0:QuantGroup)
  let S₁ := quantGroupEval x u z q (0:QuantGroup)
  let P₀ := quantGroupEval x u z p g
  let P₁ := quantGroupEval x u z q k'
  let C (i : O) : QuantSourceChoice P k s := (p,(g,i))
  let E (r : O) : QuantSourceChoice P k s := (p,(h,r))
  let C' (a : O) : QuantSourceChoice P k s := (q,(j,a))
  let E' (b : O) : QuantSourceChoice P k s := (q,(k',b))
  let W (i a : O) := quantSourceDoubleVec x u (C i) (C' a)
  let V (r b : O) := quantSourceDoubleVec x u (E r) (E' b)
  let f (i a : O) := quantSourceEval z (quantSourceRepresentative (C i)) (W i a)
  let g₁ (r b : O) := quantSourceEval z (quantSourceRepresentative (E' b)) (V r b)
  let FF (x : (O×O)×(O×O)) := quantSourceEval z (L₀ x.1.1 x.1.2) (W x.1.1 x.2.1)
  let GG (x : (O×O)×(O×O)) := quantSourceEval z (L₁ x.2.1 x.2.2) (V x.1.2 x.2.2)
  let SW (i a : O) : QuantSourceFilled P k s := .inr ⟨(C i,C' a),gj⟩
  let SV (r b : O) : QuantSourceFilled P k s := .inr ⟨(E r,E' b),hk⟩
  have aN : 0≤A₀ := Real.sqrt_nonneg _
  have bN : 0≤B₀ := Real.sqrt_nonneg _
  have fA (i a : O) : ‖f i a‖≤A₀ :=
    quant_source_U_controls_any_carried_evaluation x u z (SW i a) _
      (Or.inl (quant_source_representative_carries (C i)))
  have gA (r b : O) : ‖g₁ r b‖≤A₀ :=
    quant_source_U_controls_any_carried_evaluation x u z (SV r b) _
      (Or.inr (quant_source_representative_carries (E' b)))
  have GA (a : (O×O)×(O×O)) : ‖GG a‖≤A₀ :=
    quant_source_U_controls_any_carried_evaluation x u z (SV a.1.2 a.2.2) _ (Or.inr (car₁ _ _))
  have e₀ (a : (O×O)×(O×O)) : ‖FF a-f a.1.1 a.2.1‖≤B₀ :=
    quant_source_D0_controls_any_same_test_switch x u z (SW a.1.1 a.2.1) _ _
      ⟨(car₀ _ _).1.trans (quant_source_representative_carries (C a.1.1)).1.symm,
        Or.inl (car₀ _ _),Or.inl (quant_source_representative_carries _)⟩
  have e₁ (a : (O×O)×(O×O)) : ‖GG a-g₁ a.1.2 a.2.2‖≤B₀ :=
    quant_source_D0_controls_any_same_test_switch x u z (SV a.1.2 a.2.2) _ _
      ⟨(car₁ _ _).1.trans (quant_source_representative_carries (E' a.2.2)).1.symm,
        Or.inr (car₁ _ _),Or.inr (quant_source_representative_carries _)⟩
  let fsum := ∑ i,∑ a,f i a
  let gsum := ∑ r,∑ b,g₁ r b
  have err₁ := quantitative_cross_error FF GG f g₁ A₀ B₀ aN bN (fun a=>fA a.1.1 a.2.1) GA e₀ e₁
  have old : (∑ p : (O×O)×(O×O),FF p*star (GG p))=quantSourceOneCross x u z p q g h j k' L₀ L₁ := by
    simp only [Fintype.sum_prod_type,FF,GG,quantSourceOneCross,W,V,C,E,C',E']
  have edim : (Fintype.card ((O×O)×(O×O)):ℝ)=m^4 := by
    simp only [Fintype.card_prod,Nat.cast_mul,m]; ring
  rw [old,edim] at err₁
  let def₀ (i : O) := quantSourceEval z (quantSourceRepresentative (C i)) (quantSourceDefectVec x u (C i) q j)
  let def₁ (b : O) := quantSourceEval z (quantSourceRepresentative (E' b)) (quantSourceDefectVec x u (E' b) p h)
  have r₀ (i : O) : ‖def₀ i‖≤B₀ :=
    quant_source_E_controls_any_actual_defect_evaluation x u z _ _ _ _
      ⟨quant_source_representative_carries (C i),gj⟩
  have r₁ (b : O) : ‖def₁ b‖≤B₀ :=
    quant_source_E_controls_any_actual_defect_evaluation x u z _ _ _ _
      ⟨quant_source_representative_carries (E' b),hk.symm⟩
  have fEq : fsum=P₀-∑ i,def₀ i := by
    unfold fsum P₀ quantGroupEval
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _=>quant_source_eval_sum_other_group x u z (C i) q j gj _)
  have gEq : gsum=P₁-∑ b,def₁ b := by
    unfold gsum P₁ quantGroupEval
    rw [Finset.sum_comm,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    have su (r : O) : V r b=quantSourceDoubleVec x u (E' b) (E r) := by
      unfold V quantSourceDoubleVec
      rw [quant_double_word_swap _ _ p q (E r).2 (E' b).2 hk]
    simp only [g₁,su]
    exact quant_source_eval_sum_other_group x u z (E' b) p h hk.symm _
  have eF : ‖fsum-P₀‖≤m*B₀ := by
    rw [fEq,show P₀-(∑ i,def₀ i)-P₀= -(∑ i,def₀ i) by ring,norm_neg]
    exact slot_norm_sum_cap def₀ B₀ r₀
  have eG : ‖gsum-P₁‖≤m*B₀ := by
    rw [gEq,show P₁-(∑ b,def₁ b)-P₁= -(∑ b,def₁ b) by ring,norm_neg]
    exact slot_norm_sum_cap def₁ B₀ r₁
  have gB : ‖gsum‖≤m^2*A₀ := by
    have h := slot_norm_sum_cap (fun a : O×O=>g₁ a.1 a.2) A₀ (fun a=>gA a.1 a.2)
    rw [Fintype.sum_prod_type] at h
    simpa only [gsum,Fintype.card_prod,Nat.cast_mul,m,pow_two] using h
  have pA : ‖P₀‖≤m*A₀ := quant_source_group_sum_U_bound x u z p g
  have mN : 0≤m := by dsimp [m]; positivity
  have err₂ : ‖fsum*star gsum-P₀*star P₁‖≤(m^3+m^2)*A₀*B₀ := by
    rw [show fsum*star gsum-P₀*star P₁=(fsum-P₀)*star gsum+P₀*star (gsum-P₁) by rw [star_sub]; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_star]
    exact (add_le_add (mul_le_mul eF gB (norm_nonneg _) (mul_nonneg mN bN))
      (mul_le_mul pA eG (norm_nonneg _) (mul_nonneg mN aN))).trans_eq (by ring)
  have err₃ : ‖P₀*star P₁-S₀*star S₁‖≤(2*m*(3*m^2+2*m))*A₀*B₀ := by
    have x0 : ‖S₀‖≤m*A₀ := quant_source_group_sum_U_bound x u z p 0
    have y0 : ‖P₁‖≤m*A₀ := quant_source_group_sum_U_bound x u z q k'
    have b0 : ‖P₀-S₀‖≤(3*m^2+2*m)*B₀ := quant_source_actual_group_alignment x u z p g 0
    have b1 : ‖P₁-S₁‖≤(3*m^2+2*m)*B₀ := quant_source_actual_group_alignment x u z q k' 0
    have h := quantitative_no_square_product_error _ _ _ _ _ _ (mul_nonneg mN aN)
      (mul_nonneg (by positivity) bN) x0 y0 b0 b1
    exact h.trans_eq (by ring)
  change ‖quantSourceOneCross x u z p q g h j k' L₀ L₁-S₀*star S₁‖≤_
  rw [show quantSourceOneCross x u z p q g h j k' L₀ L₁-S₀*star S₁=
    ((quantSourceOneCross x u z p q g h j k' L₀ L₁-fsum*star gsum)+(fsum*star gsum-P₀*star P₁))+
    (P₀*star P₁-S₀*star S₁) by ring]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl |>.trans ?_)
  change ‖quantSourceOneCross x u z p q g h j k' L₀ L₁-fsum*star gsum‖≤m^4*(2*A₀*B₀) at err₁
  nlinarith only [err₁,err₂,err₃]

#print axioms quant_source_one_cross_norm_loss
end
end LeanSuite.PPTSlot

