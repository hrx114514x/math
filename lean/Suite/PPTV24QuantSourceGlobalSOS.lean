import Suite.PPTV24QuantSourceLCrossLoss
import Suite.PPTV24QuantSourceLDLoss
import Suite.PPTV24QuantOrderedSOS
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
set_option maxHeartbeats 2000000
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "O" => Fin k×Fin s

theorem quant_source_swap_four_sums {H R : Type} [Fintype H] [AddCommMonoid R]
    (f : H→H→H→H→R) :
    (∑ i,∑ r,∑ a,∑ b,f i r a b)=(∑ r,∑ i,∑ b,∑ a,f i r a b) := by
  calc
    _ = ∑ r,∑ i,∑ a,∑ b,f i r a b :=
      Finset.sum_comm (f:=fun i r=>∑ a,∑ b,f i r a b)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm (f:=fun a b=>f i r a b)

theorem quant_source_cross_test_loss (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ) (p q : X) :
    let A₀ := Real.sqrt (form (quantSourceU x u) z z).re
    let B₀ := Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re
    let m : ℝ := Fintype.card O
    let S₀ := quantGroupEval x u z p (0:QuantGroup)
    let S₁ := quantGroupEval x u z q (0:QuantGroup)
    2*(S₀*star S₁).re-2*(2*m^4+m^3+m^2+2*m*(3*m^2+2*m))*A₀*B₀≤
      quantSourceCrossByTest x u z p q := by
  dsimp only
  let L₀ (i r : O) := quantSourcePairLabel p (0,i) (1,r) (by change (0:QuantGroup) ≠ 1; decide)
  let L₁ (a b : O) := quantSourcePairLabel q (2,a) (3,b) (by change (2:QuantGroup) ≠ 3; decide)
  let F := quantSourceOneCross x u z p q 0 1 2 3 L₀ L₁
  let G := quantSourceOneCross x u z p q 1 0 3 2 (fun i r=>L₀ r i) (fun a b=>L₁ b a)
  have hf := quant_source_one_cross_norm_loss x u z p q 0 1 2 3 (by decide) (by decide) L₀ L₁
    (fun i r=>(quant_source_pair_label_carries p (0,i) (1,r) (by change (0:QuantGroup) ≠ 1; decide)).1)
    (fun a b=>(quant_source_pair_label_carries q (2,a) (3,b) (by change (2:QuantGroup) ≠ 3; decide)).2)
  have hg := quant_source_one_cross_norm_loss x u z p q 1 0 3 2 (by decide) (by decide)
    (fun i r=>L₀ r i) (fun a b=>L₁ b a)
    (fun i r=>(quant_source_pair_label_carries p (0,r) (1,i) (by change (0:QuantGroup) ≠ 1; decide)).2)
    (fun a b=>(quant_source_pair_label_carries q (2,b) (3,a) (by change (2:QuantGroup) ≠ 3; decide)).1)
  let S := quantGroupEval x u z p 0*star (quantGroupEval x u z q 0)
  have rf := Complex.abs_re_le_norm (F-S)
  have rg := Complex.abs_re_le_norm (G-S)
  have lf := (abs_le.mp (rf.trans hf)).1
  have lg := (abs_le.mp (rg.trans hg)).1
  have ef : quantSourceCrossByTest x u z p q=F.re+G.re := by
    let f (i r a b : O) : ℝ :=
      (quantSourceEval z (L₀ i r) (quantSourceDoubleVec x u (p,(0,i)) (q,(2,a))) *
        star (quantSourceEval z (L₁ a b) (quantSourceDoubleVec x u (p,(1,r)) (q,(3,b))))).re
    let g (i r a b : O) : ℝ :=
      (quantSourceEval z (L₀ i r) (quantSourceDoubleVec x u (p,(1,r)) (q,(3,b))) *
        star (quantSourceEval z (L₁ a b) (quantSourceDoubleVec x u (p,(0,i)) (q,(2,a))))).re
    have eq₁ : quantSourceCrossByTest x u z p q=(∑ i,∑ r,∑ a,∑ b,(f i r a b+g i r a b)) := rfl
    rw [eq₁]
    simp only [Finset.sum_add_distrib]
    rw [quant_source_swap_four_sums g]
    have eqF : F.re=(∑ i,∑ r,∑ a,∑ b,f i r a b) := by
      simp only [F,quantSourceOneCross,Complex.re_sum,f]
    have eqG : G.re=(∑ r,∑ i,∑ b,∑ a,g i r a b) := by
      simp only [G,quantSourceOneCross,Complex.re_sum,g]
    rw [eqF,eqG]
  rw [ef]
  simp only [Complex.sub_re] at lf lg
  linarith only [lf,lg]

def quantSourceSOSConstant (P : Type) [Fintype P] (k s : ℕ) : ℝ :=
  let m : ℝ := Fintype.card (Fin k×Fin s)
  let C₁ := 2*m^2+m*(3*m^2+2*m)
  let C₂ := 2*m^4+m^3+m^2+2*m*(3*m^2+2*m)
  (Fintype.card (QuantTestAssignment P k):ℝ)^2*(C₁+C₂)

theorem quant_source_actual_global_sos (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (o : X→ℕ) (oi : Function.Injective o) (z : L×D→ℂ) :
    let A₀ := Real.sqrt (form (quantSourceU x u) z z).re
    let B₀ := Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re;
    -(quantSourceSOSConstant P k s)*A₀*B₀ ≤ (form (quantSourceL x u o) z z).re := by
  classical
  dsimp only
  let m : ℝ := Fintype.card O
  let C₁ := 2*m^2+m*(3*m^2+2*m)
  let C₂ := 2*m^4+m^3+m^2+2*m*(3*m^2+2*m)
  let A₀ := Real.sqrt (form (quantSourceU x u) z z).re
  let B₀ := Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re
  let S (p : X) := quantGroupEval x u z p (0:QuantGroup)
  have h0 : 0≤A₀*B₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 : 0≤C₁*A₀*B₀ := by dsimp [C₁,m,A₀,B₀]; positivity
  have h2 : 0≤C₂*A₀*B₀ := by dsimp [C₂,m,A₀,B₀]; positivity
  have hd (p : X) : (S p*star (S p)).re-(C₁+C₂)*A₀*B₀≤quantSourceDiagByTest x u z p := by
    have H : (S p*star (S p)).re-C₁*A₀*B₀≤quantSourceDiagByTest x u z p :=
      quant_source_diagonal_test_loss x u z p
    linarith only [H,h2]
  have hc (p q : X) (hp : o p<o q) : 2*(S p*star (S q)).re-2*(C₁+C₂)*A₀*B₀≤quantSourceCrossByTest x u z p q := by
    have H : 2*(S p*star (S q)).re-2*C₂*A₀*B₀≤quantSourceCrossByTest x u z p q :=
      quant_source_cross_test_loss x u z p q
    linarith only [H,h1]
  have H := quant_source_ordered_loss_bound o oi S (quantSourceDiagByTest x u z)
    (quantSourceCrossByTest x u z) (C₁+C₂) A₀ B₀ hd (fun p q hp=>hc p q hp)
  rwa [←quant_source_L_form_by_tests x u z o] at H

#print axioms quant_source_actual_global_sos
end
end LeanSuite.PPTSlot

