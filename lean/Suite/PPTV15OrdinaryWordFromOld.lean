import Suite.PPTV15OrdinaryTensor
import Suite.PPTV15OrdinaryLocal
import Suite.PPTV15BobProductProjectors

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
variable [DecidableEq R] [DecidableEq A] [DecidableEq B]
local notation "form" => LeanSuite.GlueV10.form

theorem quadSize_productVec (a : A→ℂ) (b : B→ℂ) :
    quadSize (fun ij : A×B => a ij.1*b ij.2)=quadSize a*quadSize b := by
  simp only [quadSize,Fintype.sum_prod_type,Complex.normSq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

/-- True ordinary-word cost from the actual old projected pair
expectation. The designated slot uses the old t^N error, one other
slot pays the old trace bound, and all remaining slots share α. -/
theorem ordinary_word_cost_from_old (X : Matrix (A×B) (A×B) ℂ) (hX : X.PosSemidef)
    (α : A→ℂ) (a : R→A→ℂ) (Q : R→Matrix B B ℂ)
    (hQ : ∀ j, (Q j).IsHermitian) (hi : ∀ j, Q j*Q j=Q j)
    (P : Matrix A A ℂ) (hP : P.IsHermitian) (hPi : P*P=P)
    (r s : R) (hrs : r≠s) (ha : P*ᵥa r=a r)
    (hα : form (bobMarginal X) α α=1) (ho : ∀ j, j≠r → j≠s → a j=α)
    (t C₀ C₁ : ℝ) (N : ℕ) (ht : 0<t) (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (h0 : ((P ⊗ₖ Q r)*X).trace.re≤C₀*t^N) (h1 : X.trace.re≤C₁/t)
    (y : R→B) :
    let b := fun j k => Q j k (y j)
    let v := tensorProductVec_regroup_factor a b
    let M₀ := entryMass (pairOuter (fun ij : A×B => a r ij.1 * b r ij.2)
      (fun ij : A×B => a r ij.1 * b r ij.2))
    (form (partyTensorPower (fun _ : R => X)) v v).re ≤
      ((M₀*C₀)*(C₁*quadSize (a s)))*(t^N/t) := by
  dsimp only
  let b := fun j k => Q j k (y j)
  let M₀ := entryMass (pairOuter (fun ij : A×B => a r ij.1 * b r ij.2)
      (fun ij : A×B => a r ij.1 * b r ij.2))
  have qnorm (j : R) : quadSize (b j)≤1 := projector_column_quadSize (Q j) (hQ j) (hi j) (y j)
  have bf : Q r*ᵥb r=b r := by
    change Q r*ᵥ(fun k => Q r k (y r))=_
    have ee := congrArg (fun M : Matrix B B ℂ => M*ᵥ(Pi.single (y r) (1:ℂ))) (hi r)
    simpa only [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one] using ee
  apply ordinary_product_word_cost (fun _ : R => X) a b r s hrs t (M₀*C₀) (C₁*quadSize (a s)) N ht
      (mul_nonneg (entryMass_nonneg _) hC₀)
  · intro j
    exact hX.2 _
  · have loc := marked_product_local_bound X hX P (Q r) hP (hQ r) hPi (hi r) (a r) (b r) ha bf
    exact loc.trans (by
      have e := mul_le_mul_of_nonneg_left h0 (entryMass_nonneg
        (pairOuter (fun ij : A×B => a r ij.1*b r ij.2) (fun ij : A×B => a r ij.1*b r ij.2)))
      simpa only [M₀,mul_assoc] using e)
  · have he := psd_quad_le_trace_mul_norm X hX (fun ij => a s ij.1*b s ij.2)
    rw [quadSize_productVec] at he
    have hq : quadSize (a s)*quadSize (b s)≤quadSize (a s) := by
      simpa using mul_le_mul_of_nonneg_left (qnorm s) (quadSize_nonneg (a s))
    have hnn : 0≤X.trace.re := psd_trace_re_nonneg X hX
    calc
      _ ≤ X.trace.re*quadSize (a s) := he.trans (mul_le_mul_of_nonneg_left hq hnn)
      _ ≤ (C₁/t)*quadSize (a s) := mul_le_mul_of_nonneg_right h1 (quadSize_nonneg _)
      _ = _ := by ring
  · intro j hj hs
    rw [ho j hj hs]
    have G := fixed_alpha_product_bound X hX α (b j)
    rw [hα,Complex.one_re,one_mul] at G
    exact G.trans (qnorm j)

#print axioms ordinary_word_cost_from_old
end
end LeanSuite.PPTSlot
