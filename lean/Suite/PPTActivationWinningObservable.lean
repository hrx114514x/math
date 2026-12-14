import Suite.PPTActivationClassicalProduct
import Suite.PPTActivationSchmidtCone
import Suite.PPTActivationBorn
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationFiniteGame PPTActivationEffects
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 6100000
variable {A B X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B]
local notation "C" => Matrix (A×B) (A×B) ℂ
local notation "form" => LeanSuite.GlueV10.form

def winningCoefficient (win : X→Y→L→M→Prop) (x : X) (y : Y) (a : L) (b : M) : ℝ := by
  classical exact if win x y a b then 1 else 0

def winningObservable (win : X→Y→L→M→Prop) (q : X→Y→ℝ)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ) : C :=
  ∑ x,∑ y,∑ a,∑ b,((q x y*winningCoefficient win x y a b:ℝ):ℂ)•(U x a⊗ₖV y b)

theorem winning_coefficient_nonneg (win : X→Y→L→M→Prop) (x : X) (y : Y) (a : L) (b : M) :
    0≤winningCoefficient win x y a b := by
  unfold winningCoefficient
  split <;> norm_num

theorem winning_observable_pos (win : X→Y→L→M→Prop) (q : X→Y→ℝ)
    (q0 : ∀ x y,0≤q x y)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y)) :
    (winningObservable win q U V).PosSemidef := by
  unfold winningObservable
  apply quant_source_psd_finite_sum Finset.univ _; intro x _
  apply quant_source_psd_finite_sum Finset.univ _; intro y _
  apply quant_source_psd_finite_sum Finset.univ _; intro a _
  apply quant_source_psd_finite_sum Finset.univ _; intro b _
  exact PPTActivationEffects.nonneg_smul (kronecker_psd_explicit _ _ ((u x).1 a) ((v y).1 b))
    (mul_nonneg (q0 x y) (winning_coefficient_nonneg _ _ _ _ _))

theorem winning_observable_PT (win : X→Y→L→M→Prop) (q : X→Y→ℝ)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ) :
    ptWord (winningObservable win q U V)=winningObservable win q U (fun y b=>(V y b)ᵀ) := by
  ext i j
  simp only [ptWord,winningObservable,Matrix.sum_apply,Matrix.smul_apply,Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]

theorem transpose_povm (V : M→Matrix B B ℂ) (v : POVM V) : POVM (fun b=>(V b)ᵀ) := by
  refine ⟨fun b=>(v.1 b).transpose,?_⟩
  rw [←Matrix.transpose_sum,v.2,Matrix.transpose_one]

theorem transpose_winning_observable_pos (win : X→Y→L→M→Prop) (q : X→Y→ℝ)
    (q0 : ∀ x y,0≤q x y) (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y)) :
    (ptWord (winningObservable win q U V)).PosSemidef := by
  rw [winning_observable_PT]
  exact winning_observable_pos win q q0 U _ u (fun y=>transpose_povm _ (v y))

theorem winning_observable_trace (win : X→Y→L→M→Prop) (q : X→Y→ℝ)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ) (R : C) :
    (winningObservable win q U V*R).trace.re=
      ∑ x,∑ y,∑ a,∑ b,q x y*winningCoefficient win x y a b*(weight R (U x a) (V y b)).re := by
  simp only [winningObservable,weight,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem winning_observable_perfect (win : X→Y→L→M→Prop) (q : X→Y→ℝ)
    (qm : ∑ x,∑ y,q x y=1)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y))
    (R : C) (rt : R.trace=1)
    (perfect : ∀ x y a b,¬win x y a b→weight R (U x a) (V y b)=0) :
    (winningObservable win q U V*R).trace.re=1 := by
  rw [winning_observable_trace,←qm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have eq (a : L) (b : M) :
      q x y*winningCoefficient win x y a b*(weight R (U x a) (V y b)).re =
      q x y*(weight R (U x a) (V y b)).re := by
    classical
    by_cases e : win x y a b
    · simp [winningCoefficient,e]
    · simp [winningCoefficient,e,perfect x y a b e]
  simp only [eq,←Finset.mul_sum,←Complex.re_sum,PPTActivationBorn.sum_weight R rt _ _ (u x) (v y),
    Complex.one_re,mul_one]

#print axioms winning_observable_pos
#print axioms transpose_winning_observable_pos
#print axioms winning_observable_perfect
end
end PPTActivationSchmidt
