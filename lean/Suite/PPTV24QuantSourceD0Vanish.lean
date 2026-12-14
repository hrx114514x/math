import Suite.PPTV24QuantSourceArrays
import Suite.PPTV24QuantGramEntryTrace
import Suite.PPTV24QuantSourceLForm
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
set_option maxHeartbeats 2200000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "X" => QuantTestAssignment P k
local notation "Y" => (QuantSlot k→B)
local notation "M" => Matrix (L×D) (L×D) ℂ

def quantSourceTestVector [DecidableEq X] (p : X) : L→ℂ :=
  fun l=>if l.1=p then 1 else 0

theorem quant_marginal_sum_left {A B T : Type} [Fintype B] [Fintype T]
    (F : T→Matrix (A×B) (A×B) ℂ) : marginalL (∑ i,F i)=∑ i,marginalL (F i) := by
  ext i j
  simp only [marginalL,Matrix.sum_apply]
  exact Finset.sum_comm

def quantLocalContraction (w : D→ℂ) (R : Matrix (D×Y) (D×Y) ℂ) : Matrix Y Y ℂ :=
  fun i j=>∑ d : D, ∑ e : D,w d*star (w e)*R (d,i) (e,j)

theorem quant_source_entry_tensor_rank_one_factor
    (v : L→ℂ) (w : D→ℂ) (R : Matrix (D×Y) (D×Y) ℂ) :
    entryContract (quantSourceGram (prodVec v w)) R=
      pairOuter v v⊗ₖquantLocalContraction w R := by
  ext a b
  simp only [entryContract,quantSourceGram,pairOuter,prodVec,Matrix.of_apply,
    Matrix.kronecker_apply,Matrix.kroneckerMap_apply,quantLocalContraction,star_mul']
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  ring

theorem quant_source_marginal_kronecker {A B : Type} [Fintype B]
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    marginalL (U⊗ₖV)=V.trace•U := by
  ext i j
  simp only [marginalL,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,Matrix.trace,
    Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  simp only [Matrix.diag]
  ring_nf

theorem quant_source_test_eval_label_basis [DecidableEq X] [DecidableEq L] (q : X) (l : L) :
    star (quantSourceBasis l) ⬝ᵥ quantSourceTestVector q=quantSourceTestVector q l := by
  simp only [dotProduct,Pi.star_apply,quantSourceBasis,Pi.single_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro t _ ne; simp [ne]
  · simp

theorem quant_source_label_difference_annihilates_test [DecidableEq X] [DecidableEq L]
    (q : X) (l l' : L) (e : l.1=l'.1) :
    pairOuter (quantSourceBasis l-quantSourceBasis l') (quantSourceBasis l-quantSourceBasis l')
      *ᵥquantSourceTestVector q=0 := by
  have ex : star (quantSourceBasis l-quantSourceBasis l') ⬝ᵥ quantSourceTestVector q=0 := by
    rw [star_sub,sub_dotProduct,quant_source_test_eval_label_basis,quant_source_test_eval_label_basis]
    simp [quantSourceTestVector,e]
  funext j
  simp only [Matrix.mulVec,dotProduct,pairOuter,Pi.zero_apply]
  have E :
      (∑ i,(quantSourceBasis l-quantSourceBasis l') j*star ((quantSourceBasis l-quantSourceBasis l') i)*
        quantSourceTestVector q i)=
      (quantSourceBasis l-quantSourceBasis l') j *
      (star (quantSourceBasis l-quantSourceBasis l') ⬝ᵥ quantSourceTestVector q) := by
    simp only [dotProduct,Pi.star_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  rw [E,ex,mul_zero]

theorem quant_source_sum_mulVec {ι α β : Type} [Fintype ι] [Fintype β]
    (S : ι→Matrix α β ℂ) (v : β→ℂ) : (∑ i,S i)*ᵥv=∑ i,(S i)*ᵥv := by
  funext a
  simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

theorem quant_source_scalar_mulVec {α β : Type} [Fintype β]
    (c : ℂ) (M' : Matrix α β ℂ) (v : β→ℂ) :
    (c • M')*ᵥv=c • (M'*ᵥv) := by
  funext a
  simp only [Matrix.mulVec,dotProduct,Matrix.smul_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem quant_source_D0_no_marginal_test_contribution [DecidableEq X]
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (R : Matrix (D×Y) (D×Y) ℂ) (q : X) :
    marginalL (entryContract (quantSourceD0 x u) R)*ᵥquantSourceTestVector q=0 := by
  classical
  unfold quantSourceD0
  simp only [quant_entryContract_sum_left,quant_marginal_sum_left,quant_source_sum_mulVec]
  apply Finset.sum_eq_zero
  intro e _
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro l' _
  split_ifs with h
  · rw [quant_source_entry_tensor_rank_one_factor,quant_source_marginal_kronecker,quant_source_scalar_mulVec]
    refine Eq.trans (congrArg (fun w : L→ℂ => (quantLocalContraction (quantSourceFilledVec x u e) R).trace • w) ?_) (smul_zero _)
    convert (quant_source_label_difference_annihilates_test q l l' h.1) using 2 <;> try rfl
    ext a b
    simp only [pairOuter,Pi.sub_apply,quantSourceBasis,Pi.single_apply]
    split_ifs <;> simp_all
  · funext j
    simp [Matrix.mulVec,dotProduct,entryContract,marginalL]

#print axioms quant_source_D0_no_marginal_test_contribution
end
end LeanSuite.PPTSlot

