import Suite.PPTV15ChoiPSD
import Suite.PPTV15SupportedTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {D B : Type} [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
local notation "M" => Matrix D D ℂ
local notation "N" => Matrix (D×B) (D×B) ℂ

theorem trace_bob_contract (A : M) (V : Matrix B B ℂ) (X : N) :
    (V*contractLocal A X).trace=((Aᵀ ⊗ₖ V)*X).trace := by
  simp only [contractLocal,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.transpose_apply]
  simp_rw [Finset.mul_sum]
  let f (b c : B) (d e : D) := V b c*A d e*X (d,c) (e,b)
  calc
    _ = ∑ b, ∑ c, ∑ d, ∑ e, f b c d e := by
      simp only [f,mul_assoc]
    _ = ∑ b, ∑ d, ∑ c, ∑ e, f b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ e, ∑ c, f b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = ∑ b, ∑ e, ∑ d, ∑ c, f b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = ∑ e, ∑ b, ∑ d, ∑ c, f b c d e := Finset.sum_comm
    _ = _ := by
      simp only [f]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro c _
      ring

/-- Supported domination preserves the Bob restriction, so the
source's ordinary-pair transfer multiplies its prior dyadic estimate
only by the O(t⁻³) Choi norm. -/
theorem paired_contract_supported_bound (P A : M) (V : Matrix B B ℂ) (X : N)
    (hP : P.IsHermitian) (hPP : P*P=P) (hA : A.IsHermitian) (hAT : Aᵀ=A)
    (hs : P*A*P=A) (hV : V.PosSemidef) (hX : X.PosSemidef)
    (K : ℝ) (hK : entryMass A≤K) :
    (V*contractLocal A X).trace.re ≤ K*((P ⊗ₖ V)*X).trace.re := by
  rw [trace_bob_contract,hAT]
  have hd := kronecker_psd_explicit _ V (real_smul_proj_dominates P A hP hPP hA hs K hK) hV
  have hD : ((((K:ℂ)•P)-A) ⊗ₖ V)=((K:ℂ)•(P ⊗ₖ V))-(A ⊗ₖ V) := by
    ext i j
    simp only [Matrix.kroneckerMap_apply,Matrix.kronecker_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [hD] at hd
  have e := psd_product_trace_re_nonneg _ _ hd hX
  rw [Matrix.sub_mul,smul_mul_assoc,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  linarith

#print axioms paired_contract_supported_bound
end
end LeanSuite.PPTSlot
