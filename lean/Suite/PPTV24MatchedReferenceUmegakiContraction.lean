import Suite.PPTV24MatchedReferenceUmegaki
import Suite.PPTV24MatchedReferenceKernelSupport
import Suite.PPTV24FastResetCompleteDeficit

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
set_option maxHeartbeats 2000000
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (R×A) (R×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem matched_reference_canonical_psd (X : C) (hX : X.PosSemidef) :
    (matchedReferenceProduct X).PosSemidef := by
  have dp : (J (depolarizeMap : L)).PosSemidef := depolarize_choi_rational_ppt.1
  have He := amplifiedEndo_pos (depolarizeMap : L) dp X hX
  rw [amplifiedEndo_depolarizing_exact] at He
  simpa [matchedReferenceProduct] using He

theorem matched_reference_kernel_subset_joint (X : C) (hX : X.PosSemidef) (w : R×A→ℂ)
    (h : (matchedReferenceProduct X)*ᵥw=0) : X*ᵥw=0 := by
  classical
  let d : ℝ := Fintype.card A
  let c : ℂ := (d⁻¹:ℝ)
  have hd : 0<d := by dsimp [d]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  have hc : c≠0 := by dsimp [c]; exact_mod_cast inv_ne_zero hd.ne'
  have hv (b : A) : (marginalL X)*ᵥ(fun a=>w (a,b))=0 := by
    ext a
    have H := congrFun h (a,b)
    change (((marginalL X)⊗ₖ(c•(1:M)))*ᵥw) (a,b)=0 at H
    rw [matched_reference_product_mulVec] at H
    exact (mul_eq_zero.mp H).resolve_left hc
  have hs (b : A) : X*ᵥreferenceSliceEmbed (fun a=>w (a,b)) b=0 :=
    matched_reference_kernel_slice X hX _ (hv b) b
  let e (b : A) := referenceSliceEmbed (fun a=>w (a,b)) b
  have he : (∑ b,e b)=w := by
    ext p
    simp [e,referenceSliceEmbed,Finset.sum_apply,Finset.sum_ite_eq']
  have he' : X*ᵥ(∑ b,e b)=∑ b,X*ᵥe b := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [←he,he']
  simp [e,hs]

/-- For every finite reference and every density matrix, the canonical
matched-reference Umegaki trace is finite in the support sense and
contracts by the actual retention coefficient of any bistochastic
reset mixture. The tensorized statement is a separate result. -/
theorem complete_reference_Umegaki_contract (G : L) (cg : (J G).PosSemidef)
    (ug : G 1=1) (tg : ∀ X,(G X).trace=X.trace)
    (X : C) (xp : X.PosSemidef) (xt : X.trace.re=1) (u : ℝ) (u0 : 0≤u) (u1 : u≤1)
    (yp : (amplifiedEndo (mixDepolarize G u) X).PosSemidef) :
    let Y := amplifiedEndo (mixDepolarize G u) X
    matchedReferenceUmegakiTrace Y yp.1 (matched_reference_canonical_psd Y yp).1≤
      u*matchedReferenceUmegakiTrace X xp.1 (matched_reference_canonical_psd X xp).1 := by
  let Y := amplifiedEndo (mixDepolarize G u) X
  have hYM : marginalL Y=marginalL X := by
    rw [amplifiedEndo_marginal]
    intro Z
    simp [mixDepolarize,tg,depolarize_bistock_actual.2,Matrix.trace_add,Matrix.trace_smul]
    ring
  have hYtrace : Y.trace.re=1 := by
    rw [←link_input_marginal_trace Y,hYM,link_input_marginal_trace,xt]
  change matchedReferenceUmegakiTrace Y yp.1 (matched_reference_canonical_psd Y yp).1≤_
  rw [matched_reference_Umegaki_trace_eq_deficit Y yp hYtrace,
    matched_reference_Umegaki_trace_eq_deficit X xp xt]
  exact complete_reference_entropy_deficit_contract G cg ug tg X xp xt u u0 u1 yp

#print axioms matched_reference_canonical_psd
#print axioms matched_reference_kernel_subset_joint
#print axioms complete_reference_Umegaki_contract
end
end LeanSuite.PPTSlot
