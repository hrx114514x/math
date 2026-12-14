import Suite.PPTV24QuantSourceLMassReindex
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form marginalL)
noncomputable section
set_option maxHeartbeats 1500000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "Y" => (QuantSlot k→B)
local notation "O" => (Fin k×Fin s)

theorem quant_source_form_sum_vec_left {I T : Type} [Fintype I] [Fintype T]
    (W : Matrix I I ℂ) (v : T→I→ℂ) (w : I→ℂ) :
    form W (∑ j,v j) w=∑ j,form W (v j) w := by
  simp only [form,star_sum,dotProduct,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

theorem quant_source_form_sum_vec_right {I T : Type} [Fintype I] [Fintype T]
    (W : Matrix I I ℂ) (v : I→ℂ) (w : T→I→ℂ) :
    form W v (∑ j,w j)=∑ j,form W v (w j) := by
  unfold form
  rw [show W*ᵥ(∑ j,w j)=∑ j,W*ᵥw j from by
    funext i
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_comm]
  exact slotEvaluation_sum v (fun i=>W*ᵥw i)

theorem quant_source_sum_sym_marginal_form {I J S T : Type}
    [Fintype I] [Fintype J] [Fintype S] [Fintype T] (R : Matrix (I×J) (I×J) ℂ)
    (v : S→I→ℂ) (w : T→I→ℂ) :
    (∑ i,∑ j,quantSymMarginalForm R (v i) (w j))=
      quantSymMarginalForm R (∑ i,v i) (∑ j,w j) := by
  simp only [quantSymMarginalForm,star_sum,quant_source_form_sum_vec_left,
    quant_source_form_sum_vec_right,←Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j=>form (marginalL R) (star (w j)) (star (v i))),
    Finset.sum_comm (f:=fun j i=>form (marginalL R) (star (v i)) (star (w j)))]

def quantSourceGroupSumVec (x : A→ℂ) (u : P→Fin s→A→ℂ) (p : X) (g : QuantGroup) : D→ℂ :=
  ∑ i : O,quantSourceSingleVec x u (p,(g,i))

def quantSourcePairGroupsSumVec (x : A→ℂ) (u : P→Fin s→A→ℂ) (p q : X) (g h : QuantGroup) : D→ℂ :=
  ∑ i : O,∑ j : O,quantSourceDoubleVec x u (p,(g,i)) (q,(h,j))

theorem quant_source_diag_mass_factored (R : Matrix (D×Y) (D×Y) ℂ)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (p : X) :
    quantSourceDiagMassByTest R x u p=
      quantSymMarginalForm R (quantSourceGroupSumVec x u p 0) (quantSourceGroupSumVec x u p 1) := by
  exact quant_source_sum_sym_marginal_form R
    (fun i : O=>quantSourceSingleVec x u (p,(0,i))) (fun j : O=>quantSourceSingleVec x u (p,(1,j)))

theorem quant_source_cross_mass_factored (R : Matrix (D×Y) (D×Y) ℂ)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (p q : X) :
    quantSourceCrossMassByTest R x u p q=
      quantSymMarginalForm R (quantSourcePairGroupsSumVec x u p q 0 2)
        (quantSourcePairGroupsSumVec x u p q 1 3) := by
  let a (i j : O) := quantSourceDoubleVec x u (p,(0,i)) (q,(2,j))
  let b (i j : O) := quantSourceDoubleVec x u (p,(1,i)) (q,(3,j))
  calc
    _ = ∑ i : O,∑ r : O,∑ j : O,∑ s' : O,quantSymMarginalForm R (a i r) (b j s') := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm (f:=fun j r=>∑ s' : O,quantSymMarginalForm R (a i r) (b j s'))
    _ = _ := by
      have E := quant_source_sum_sym_marginal_form R
        (fun z : O×O=>a z.1 z.2) (fun z : O×O=>b z.1 z.2)
      simpa only [Fintype.sum_prod_type,quantSourcePairGroupsSumVec,a,b] using E

#print axioms quant_source_diag_mass_factored
#print axioms quant_source_cross_mass_factored
end
end LeanSuite.PPTSlot

