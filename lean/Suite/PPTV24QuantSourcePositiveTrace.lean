import Suite.PPTV24QuantSourceLTrace
import Suite.PPTV24QuantSourcePT
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
set_option maxHeartbeats 2500000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "Y" => (QuantSlot k→B)
local notation "X" => QuantTestAssignment P k
local notation "F" => QuantSourceFilled P k s
local notation "C" => QuantSourceChoice P k s

theorem quant_source_basis_difference_orthogonality [DecidableEq L] (l j : L) :
    star (quantSourceBasis l-quantSourceBasis j) ⬝ᵥ
      (quantSourceBasis l-quantSourceBasis j)= if l=j then 0 else 2 := by
  by_cases e : l=j
  · simp [e]
  · simp only [star_sub,sub_dotProduct,dotProduct_sub,quant_source_basis_orthogonality,
      if_pos rfl,if_neg e,if_neg (Ne.symm e),sub_zero,zero_sub]
    norm_num

theorem quant_source_entryContract_gram_basis_trace [DecidableEq L]
    (l : L) (w : D→ℂ) (R : Matrix (D×Y) (D×Y) ℂ) (r : star w=w) :
    (entryContract (quantSourceGram (prodVec (quantSourceBasis l) w)) R).trace=
        form (marginalL R) w w := by
  rw [quantSourceGram,quant_source_tensor_outer_factor,quant_source_entryContract_tensor_trace,r,
    quant_source_basis_orthogonality,if_pos rfl,mul_one]

theorem quant_source_entryContract_gram_difference_trace [DecidableEq L]
    (l j : L) (w : D→ℂ) (R : Matrix (D×Y) (D×Y) ℂ) (r : star w=w) :
    (entryContract (quantSourceGram (prodVec (quantSourceBasis l-quantSourceBasis j) w)) R).trace=
        form (marginalL R) w w*(if l=j then 0 else 2) := by
  rw [quantSourceGram,quant_source_tensor_outer_factor,quant_source_entryContract_tensor_trace,r,
    quant_source_basis_difference_orthogonality]

theorem quant_source_const_bound_finite_sum {T : Type} [Fintype T] (f : T→ℝ) (c : ℝ)
    (h : ∀ i,f i≤c) : ∑ i,f i≤(Fintype.card T:ℝ)*c := by
  calc
    _ ≤ ∑ _ : T,c := Finset.sum_le_sum (fun i _=>h i)
    _ = _ := by simp

theorem quant_source_literal_positive_arrays_trace_bounds
    (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i)
    (R : Matrix (D×Y) (D×Y) ℂ) (J E : ℝ) (j0 : 0≤J) (e0 : 0≤E)
    (hf : ∀ w : F,(form (marginalL R) (quantSourceFilledVec x u w) (quantSourceFilledVec x u w)).re≤J)
    (he : ∀ (w : C) (q : X) (g : QuantGroup),w.2.1≠g →
      (form (marginalL R) (quantSourceDefectVec x u w q g) (quantSourceDefectVec x u w q g)).re≤E) :
    (entryContract (quantSourceU x u) R).trace.re≤(Fintype.card F:ℝ)*(Fintype.card L:ℝ)*J ∧
    (entryContract (quantSourceD0 x u) R).trace.re≤(Fintype.card F:ℝ)*(Fintype.card L:ℝ)^2*(2*J) ∧
    (entryContract (quantSourceE x u) R).trace.re≤
      (Fintype.card C:ℝ)*(Fintype.card L:ℝ)*(Fintype.card X:ℝ)*4*E := by
  classical
  have rf (w : F) : star (quantSourceFilledVec x u w)=quantSourceFilledVec x u w :=
     funext (quant_source_filled_vec_reality x u xr ur w)
  have re (w : C) (q : X) (g : QuantGroup) :
      star (quantSourceDefectVec x u w q g)=quantSourceDefectVec x u w q g :=
     funext (quant_source_defect_vec_reality x u xr ur w q g)
  constructor
  · unfold quantSourceU
    simp only [quant_source_trace_linear_sum,Complex.re_sum]
    rw [mul_assoc]
    apply quant_source_const_bound_finite_sum
    intro w
    apply quant_source_const_bound_finite_sum
    intro l
    split_ifs
    · rw [quant_source_entryContract_gram_basis_trace _ _ _ (rf w)]
      exact hf w
    · simpa [entryContract,Matrix.trace,Matrix.diag_apply] using j0
  constructor
  · unfold quantSourceD0
    simp only [quant_source_trace_linear_sum,Complex.re_sum]
    rw [pow_two,mul_assoc,mul_assoc]
    apply quant_source_const_bound_finite_sum
    intro w
    apply quant_source_const_bound_finite_sum
    intro l
    apply quant_source_const_bound_finite_sum
    intro j
    split_ifs
    · rw [quant_source_entryContract_gram_difference_trace _ _ _ _ (rf w)]
      split_ifs
      · simpa using mul_nonneg (show (0:ℝ)≤2 by norm_num) j0
      · norm_num [Complex.mul_re]
        linarith only [hf w]
    · simpa [entryContract,Matrix.trace,Matrix.diag_apply] using mul_nonneg (show (0:ℝ)≤2 by norm_num) j0
  · unfold quantSourceE
    simp only [quant_source_trace_linear_sum,Complex.re_sum]
    have n : (Fintype.card QuantGroup:ℝ)=4 := by norm_num [QuantGroup]
    rw [←n,mul_assoc,mul_assoc,mul_assoc]
    apply quant_source_const_bound_finite_sum
    intro w
    apply quant_source_const_bound_finite_sum
    intro l
    apply quant_source_const_bound_finite_sum
    intro q
    apply quant_source_const_bound_finite_sum
    intro g
    split_ifs with hh
    · rw [quant_source_entryContract_gram_basis_trace _ _ _ (re w q g)]
      exact he w q g hh.2
    · simpa [entryContract,Matrix.trace,Matrix.diag_apply] using e0

#print axioms quant_source_literal_positive_arrays_trace_bounds
end
end LeanSuite.PPTSlot

