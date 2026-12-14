import Suite.PPTV15ActualTransitionEstimates
import Suite.PPTV15VariableSupportClosure

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A B G : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B] [Fintype G]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [DecidableEq B] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀
local notation "M" => Matrix D D ℂ
local notation "form" => LeanSuite.GlueV10.form

/-- Actual finite §5 transition inequalities. An old PPT-factor Choi
tensor with trace O(t⁻¹) and normalized anchor produces O(t⁻⁵) total
trace and O(t) exact-test anchor errors after the source's specified
completion. Only the already verified finite completion certificate
(PSD, real and uniform norm) and its actual input data are assumed. -/
theorem actual_variable_transition_estimates
    (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (uU : ∀ q r i, u q r i∈U q r i)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (αr : ∀ i, star (α i)=α i)
    (J : Q→R→Finset F) (hz : ∀ q r i, i∉J q r → u q r i=0)
    (P0 : L→M) (hP0 : ∀ p, (P0 p).IsHermitian) (hPi0 : ∀ p, P0 p*P0 p=P0 p)
    (hPr0 : ∀ p, EntryReal (P0 p)) (hPf0 : ∀ p v, v∈fullTestSpace α S U p → P0 p*ᵥv=v)
    (hcols0 : ∀ p d, (fun a => P0 p a d)∈fullTestSpace α S U p)
    (b : Q→L₀→L₀→G→D→ℂ)
    (hb : ∀ q a a' i, b q a a' i∈restrictLabelSpaces J (fullTestSpace α S U) (q,a) ⊓
      restrictLabelSpaces J (fullTestSpace α S U) (q,a'))
    (m : ℝ→ℂ) (X : ℝ→Matrix (A×B) (A×B) ℂ)
    (ε C K : ℝ) (hC : 0≤C) (hK : 0≤K)
    (hX : ∀ t, 0<t → t≤ε → (X t).PosSemidef)
    (htr : ∀ t, 0<t → t≤ε → (X t).trace.re≤C/t)
    (hα : ∀ t, 0<t → t≤ε → form (bobMarginal (X t)) α α=1) :
    let CC (t : ℝ) := symmetricPart (assembleC1 α S u pick) +
      ((t^3:ℝ):ℂ)•labelProjector (restrictLocalProjectors J P0) + (m t)•realGroupedC0 b
    (∀ t, 0<t → t≤ε → t≤1 → (CC t).PosSemidef ∧ EntryReal (CC t) ∧ entryMass (CC t)≤K/t^3) →
    ∃ H : ℝ, 0≤H ∧ ∀ t, 0<t → t≤ε → t≤1 →
      let Z := entryContract (CC t) (partyTensorPower fun _ : R => X t)
      Z.trace.re≤(Fintype.card L:ℝ)*K*H/t^5 ∧
      (∀ q, |(collapseTest Z q q).trace.re-1|≤(Fintype.card L₀:ℝ)*H*t) ∧
      (∀ q q', q≠q' →
        (collapseTest Z q q+collapseTest Z q' q'-collapseTest Z q q'-collapseTest Z q' q).trace.re ≤
          (2*((Fintype.card L₀:ℝ)*H))*t) := by
  dsimp only
  intro hCC
  let P := restrictLocalProjectors J P0
  let Kloc := restrictLabelSpaces J (fullTestSpace α S U)
  have hP (a : L) : (P a).IsHermitian := by
    by_cases he : allowedMarkLabel J a <;> simp [P,restrictLocalProjectors,he,hP0]
  have hPi (a : L) : P a*P a=P a := by
    by_cases he : allowedMarkLabel J a <;> simp [P,restrictLocalProjectors,he,hPi0]
  have hPr (a : L) : EntryReal (P a) := by
    by_cases he : allowedMarkLabel J a
    · simpa [P,restrictLocalProjectors,he] using hPr0 a
    · intro i j
      simp [P,restrictLocalProjectors,he]
  have hPf (a : L) (v : D→ℂ) (hv : v∈Kloc a) : P a*ᵥv=v := by
    by_cases he : allowedMarkLabel J a
    · rw [show P a=P0 a by simp [P,restrictLocalProjectors,he]]
      exact hPf0 a v (by simpa [Kloc,restrictLabelSpaces,he] using hv)
    · have ee : v=0 := by simpa [Kloc,restrictLabelSpaces,he] using hv
      subst v
      simp
  have hcols (a : L) (d : D) : (fun x => P a x d)∈fullTestSpace α S U a := by
    by_cases he : allowedMarkLabel J a
    · simpa [P,restrictLocalProjectors,he] using hcols0 a d
    · rw [show P a=0 by simp [P,restrictLocalProjectors,he]]
      change (0:D→ℂ)∈fullTestSpace α S U a
      exact Submodule.zero_mem _
  obtain ⟨H,H0,hH⟩ := actual_two_slot_projection_cost α S U P hP hPi hcols X ε C hC hX htr hα
  refine ⟨H,H0,fun t ht hte ht1 => ?_⟩
  let W := partyTensorPower (fun _ : R => X t)
  let CC := symmetricPart (assembleC1 α S u pick)+((t^3:ℝ):ℂ)•labelProjector P+(m t)•realGroupedC0 b
  obtain ⟨qPSD,qReal,qBound⟩ := hCC t ht hte ht1
  have wPSD : (bobMarginal W).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd (partyTensorPower_pos _ (fun r => hX t ht hte))
  have e0 := realGroupedC0_supported (fun q p => Kloc (q,p)) b hb P hP
    (fun q p v h => hPf (q,p) v h)
  have e1 := actualC1_variable_label_support_projector α S u U uU J hz pick P0 hP0 hPf0
  have e2 := labelProjector_idempotent P hPi
  let PP := labelProjector P
  have t2 : PP*PP*PP=PP := by change (labelProjector P*labelProjector P*labelProjector P)=_; rw [e2,e2]
  have eG : PP*CC*PP=CC := by
    simp only [CC,Matrix.mul_add,Matrix.add_mul]
    rw [support_smul PP PP t2,
        support_smul PP (realGroupedC0 b) e0, e1]
  have tr := next_trace_of_supported_completion CC W wPSD P hP hPi
    (fun p => block_hermitian CC qPSD.isHermitian p)
    (fun p => block_transpose_real CC qPSD.isHermitian qReal p)
    (support_diagonal_from_global CC P hP eG)
    K H t ht hK (fun p => (entryMass_diagonalBlock CC p).trans qBound) (hH t ht hte ht1)
  have aNorm : form (bobMarginal W) (tensorProductVec (fun _ : R => α))
      (tensorProductVec (fun _ : R => α))=1 := by
    rw [partyTensor_marginal_form]
    simp [hα t ht hte]
  have hh (q : Q) : 0≤(contractLocal (∑ a : L₀, P (q,a)) W).trace.re ∧
      (contractLocal (∑ a : L₀, P (q,a)) W).trace.re≤((Fintype.card L₀:ℝ)*H)/t^2 := by
    rw [contractLocal_sum,Matrix.trace_sum,Complex.re_sum]
    have e (a : L₀) : (contractLocal (P (q,a)) W).trace.re=((P (q,a))*bobMarginal W).trace.re := by
      have hh : (P (q,a))ᵀ=P (q,a) := by
        ext i j
        have e := congrFun (congrFun (show (P (q,a))ᴴ=P (q,a) from hP (q,a)) i) j
        simpa only [Matrix.conjTranspose_apply,Matrix.transpose_apply,hPr (q,a) j i] using e
      rw [trace_contractLocal,hh]
    simp_rw [e]
    constructor
    · apply Finset.sum_nonneg
      intro a _
      have eq : (P (q,a))ᴴ*P (q,a)=P (q,a) := by
        rw [(show (P (q,a))ᴴ=P (q,a) from hP (q,a)),hPi]
      have hp0 : (P (q,a)).PosSemidef := by
        rw [← eq]
        exact Matrix.posSemidef_conjTranspose_mul_self _
      exact psd_product_trace_re_nonneg _ _ hp0 wPSD
    · calc
        _ ≤ ∑ _a : L₀, H/t^2 := Finset.sum_le_sum (fun a _ => hH t ht hte ht1 (q,a))
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          ring
  have hh' := near_marginals_of_completion α S u four hu pick P b t (m t) W αr aNorm ht
    ((Fintype.card L₀:ℝ)*H) hh
  exact ⟨tr,hh'⟩

#print axioms actual_variable_transition_estimates
end
end LeanSuite.PPTSlot
