import Suite.PPTProductZerosAppendixModularPatternsExact

open Polynomial
open scoped Matrix BigOperators
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local instance appendixEigenPrime31 : Fact (Nat.Prime 31) := ⟨by decide⟩

abbrev PencilAppendixQuarticField := AdjoinRoot (pencilAppendixModPoly 31)

local instance appendixEigenIrred : Fact (Irreducible (pencilAppendixModPoly 31)) :=
  ⟨pencil_appendix_mod31_irreducible⟩

private abbrev V := ZMod 31
private abbrev E := PencilAppendixQuarticField

private abbrev fieldModList := pencilAppendixModCoefficients 31

def pencilAppendixFieldValue (a : List V) : E :=
  AdjoinRoot.mk (pencilAppendixModPoly 31) (appendixListPoly a)

theorem pencil_appendix_field_value_zero_of_reduction (a : List V)
    (h : appendixListTrim (appendixListMul fieldModList
            (appendixListCandidateQuotient a fieldModList)) = appendixListTrim a) :
    pencilAppendixFieldValue a = 0 := by
  apply AdjoinRoot.mk_eq_zero.mpr
  have ha := congrArg appendixListPoly h
  simp only [appendix_trim_sound,appendix_list_mul_sound,← pencil_appendix_mod_poly_literal] at ha
  exact ⟨_,ha.symm⟩

theorem pencil_appendix_field_value_eq_of_reduction (a b : List V)
    (h : let c := appendixListMinus a b
      appendixListTrim (appendixListMul fieldModList (appendixListCandidateQuotient c fieldModList)) =
        appendixListTrim c) :
    pencilAppendixFieldValue a = pencilAppendixFieldValue b := by
  have hz := pencil_appendix_field_value_zero_of_reduction (appendixListMinus a b) h
  unfold pencilAppendixFieldValue at hz ⊢
  rw [appendix_list_minus_sound,map_sub,sub_eq_zero] at hz
  exact hz

def appendixFinListSum {R : Type} [CommRing R] : (n : ℕ) → (Fin n → List R) → List R
  | 0,_ => []
  | n+1,f => appendixListAdd (f 0) (appendixFinListSum n (fun i => f i.succ))

theorem appendix_fin_list_sum_sound {R : Type} [CommRing R] (n : ℕ) (f : Fin n → List R) :
    appendixListPoly (appendixFinListSum n f) = ∑ i, appendixListPoly (f i) := by
  induction n with
  | zero => simp [appendixFinListSum,appendixListPoly]
  | succ n ih => rw [appendixFinListSum,appendix_list_add_sound,ih,Fin.sum_univ_succ]

def pencilAppendixA0Coefficients : List V := [0,28,4,7,5,21,20,0,9,21,16,11,0,8,20]

def pencilAppendixYCoefficients : Fin 5 → List V :=
  ![[8,19,19,21,16,20,18,2,19,6,11,8,20,3,22],
    [17,23,21,26,15,12,30,4,26,15,11,22,9,16,7],
    [0,25,30,23,18,17,12,8,18,23,27,30,18,19,28],
    [27,28,26,24,2,9,12,16,12,21,1,10,5,27,13],
    [11,29,28,30,11,4,21,1,18,28,12,23,10,28,23]]

def pencilAppendixFieldT : E := AdjoinRoot.root _
def pencilAppendixFieldA0 : E := pencilAppendixFieldValue pencilAppendixA0Coefficients
def pencilAppendixFieldY (i : Fin 5) : E := pencilAppendixFieldValue (pencilAppendixYCoefficients i)
def pencilAppendixFieldD (i : Fin 5) : E :=
  AdjoinRoot.of _ (pencilAppendixKrylovRates i : V)

private def appendixQuotientDenomList (i : Fin 5) : List V :=
  let d : V := pencilAppendixKrylovRates i
  appendixListAdd [d*d+1,d] pencilAppendixA0Coefficients

private def appendixQuotientWList (i : Fin 5) : List V := [-(pencilAppendixKrylovRates i : V),1]

theorem pencil_appendix_field_inverse_exact (i : Fin 5) :
    (pencilAppendixFieldD i^2 + pencilAppendixFieldT*pencilAppendixFieldD i+1+
      pencilAppendixFieldA0) * pencilAppendixFieldY i = 1 := by
  let c (j : Fin 5) := appendixListMinus
    (appendixListMul (appendixQuotientDenomList j) (pencilAppendixYCoefficients j)) [1]
  have hc : ∀ j : Fin 5, appendixListTrim (appendixListMul fieldModList
      (appendixListCandidateQuotient (c j) fieldModList)) = appendixListTrim (c j) := by native_decide
  have h := pencil_appendix_field_value_eq_of_reduction
    (appendixListMul (appendixQuotientDenomList i) (pencilAppendixYCoefficients i))
    [1] (hc i)
  simp only [pencilAppendixFieldValue,appendix_list_mul_sound,appendixQuotientDenomList,
    appendix_list_add_sound,appendixListPoly,map_add,map_mul,map_zero,mul_zero,add_zero,
    map_one,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at h
  simp only [pencilAppendixFieldD,pencilAppendixFieldT,pencilAppendixFieldA0,
    pencilAppendixFieldY,pencilAppendixFieldValue,pow_two,map_one,map_add,map_mul]
  convert h using 1 <;> ring

theorem pencil_appendix_field_y_normalized : ∑ i, pencilAppendixFieldY i = 1 := by
  have h := pencil_appendix_field_value_eq_of_reduction
    (appendixFinListSum 5 pencilAppendixYCoefficients) [1] (by native_decide)
  simpa only [pencilAppendixFieldValue,appendix_fin_list_sum_sound,map_sum,appendixListPoly,
    map_one,mul_zero,add_zero] using h

def pencilAppendixFieldW (i : Fin 5) : E := pencilAppendixFieldT - pencilAppendixFieldD i

theorem pencil_appendix_field_w_perp_y :
    pencilAppendixFieldW ⬝ᵥ pencilAppendixFieldY = 0 := by
  have h := pencil_appendix_field_value_zero_of_reduction
    (appendixFinListSum 5 (fun i => appendixListMul (appendixQuotientWList i)
      (pencilAppendixYCoefficients i))) (by native_decide)
  simp only [pencilAppendixFieldValue,appendix_fin_list_sum_sound,map_sum,appendix_list_mul_sound,
    map_mul,appendixQuotientWList,appendixListPoly,mul_zero,add_zero,map_one,mul_one,map_neg,
    map_add,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at h
  simpa only [dotProduct,pencilAppendixFieldW,sub_eq_add_neg,add_comm,
    pencilAppendixFieldT,pencilAppendixFieldD,pencilAppendixFieldY,pencilAppendixFieldValue,map_neg] using h

def pencilAppendixFieldH : Matrix (Fin 5) (Fin 5) E :=
  Matrix.diagonal (fun i => pencilAppendixFieldD i^2 + pencilAppendixFieldT*pencilAppendixFieldD i+1)
  - Matrix.of (fun _ _ => 1)

def pencilAppendixFieldK : Matrix (Fin 5) (Fin 5) E :=
  Matrix.of fun i j => (pencilAppendixFieldW ᵥ* pencilAppendixFieldH^i.val) j

theorem pencil_appendix_field_actual_eigenvector :
    pencilAppendixFieldH *ᵥ pencilAppendixFieldY = (-pencilAppendixFieldA0) • pencilAppendixFieldY := by
  ext i
  rw [pencilAppendixFieldH, Matrix.sub_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
  have o : ((Matrix.of (fun (_ _ : Fin 5) => (1:E))) *ᵥ pencilAppendixFieldY) i = 1 := by
    simpa [Matrix.mulVec,dotProduct] using pencil_appendix_field_y_normalized
  simp only [Pi.sub_apply,o,Pi.smul_apply,smul_eq_mul]
  linear_combination pencil_appendix_field_inverse_exact i

theorem pencil_appendix_field_actual_krylov_kernel :
    pencilAppendixFieldK *ᵥ pencilAppendixFieldY = 0 := by
  have hp (n : ℕ) : pencilAppendixFieldH^n *ᵥ pencilAppendixFieldY =
      (-pencilAppendixFieldA0)^n • pencilAppendixFieldY := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        pencil_appendix_field_actual_eigenvector, pow_succ, mul_smul]
  ext i
  change (pencilAppendixFieldW ᵥ* pencilAppendixFieldH^i.val) ⬝ᵥ pencilAppendixFieldY = 0
  rw [← Matrix.dotProduct_mulVec, hp, dotProduct_smul, pencil_appendix_field_w_perp_y, smul_zero]

#print axioms pencil_appendix_field_inverse_exact
#print axioms pencil_appendix_field_actual_krylov_kernel
end
end LeanSuite.PPTSlot
