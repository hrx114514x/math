import Suite.PPTV15SupportedTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {L D Y : Type} [Fintype L] [Fintype D] [Fintype Y] [DecidableEq D]
local notation "M" => Matrix D D ℂ
local notation "W" => Matrix (L×D) (L×D) ℂ

def diagonalLabelBlock (C : W) (p : L) : M :=
  C.submatrix (fun i => (p,i)) (fun i => (p,i))

theorem trace_entryContract_by_label (C : W) (X : Matrix (D×Y) (D×Y) ℂ) :
    (entryContract C X).trace.re =
      ∑ p, (contractLocal (diagonalLabelBlock C p) X).trace.re := by
  simp only [Matrix.trace,Complex.re_sum,Matrix.diag_apply,entryContract,contractLocal,
    Matrix.of_apply,Fintype.sum_prod_type,diagonalLabelBlock,Matrix.submatrix_apply]

/-- The exact total trace bound in one iteration once the individual
projector marginals are bounded. The t⁻³×t⁻² origin of t⁻⁵ is
explicit, followed by summation over fixed labels. -/
theorem next_trace_of_supported_completion (C : W) (X : Matrix (D×Y) (D×Y) ℂ)
    (hX : (bobMarginal X).PosSemidef) (P : L→M) (hp : ∀ p, (P p).IsHermitian)
    (hi : ∀ p, P p*P p=P p)
    (hh : ∀ p, (diagonalLabelBlock C p).IsHermitian)
    (htp : ∀ p, (diagonalLabelBlock C p)ᵀ=diagonalLabelBlock C p)
    (hs : ∀ p, P p*diagonalLabelBlock C p*P p=diagonalLabelBlock C p)
    (K H t : ℝ) (ht : 0<t) (hK : 0≤K)
    (hb : ∀ p, entryMass (diagonalLabelBlock C p)≤K/t^3)
    (hpB : ∀ p, (P p*bobMarginal X).trace.re≤H/t^2) :
    (entryContract C X).trace.re≤(Fintype.card L:ℝ)*K*H/t^5 := by
  rw [trace_entryContract_by_label]
  have e (p : L) : (contractLocal (diagonalLabelBlock C p) X).trace.re≤K*H/t^5 := by
    rw [trace_contractLocal,htp p]
    calc
      _ ≤ (K/t^3)*(P p*bobMarginal X).trace.re := trace_le_supported_entryMass
        (P p) _ _ (hp p) (hi p) (hh p) (hs p) hX _ (hb p)
      _ ≤ (K/t^3)*(H/t^2) := mul_le_mul_of_nonneg_left (hpB p) (by positivity)
      _ = _ := by rw [div_mul_div_comm, ← pow_add]
  calc
    _ ≤ ∑ _p : L, K*H/t^5 := Finset.sum_le_sum (fun p _ => e p)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

#print axioms next_trace_of_supported_completion
end
end LeanSuite.PPTSlot
