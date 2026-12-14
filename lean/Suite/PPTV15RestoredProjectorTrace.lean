import Suite.PPTV15RealTraceProducts
import Suite.PPTV15RationalRestoredGeometry
import Suite.PPTV15CombinedSpanTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def restoredProjectorFactors {k : ℕ} (D L : Matrix A A ℂ) (j : Fin k) (U : Matrix A A ℂ) (i : Fin k) :
    Matrix A A ℂ := if i=j then U else if i.val<j.val then D else L

theorem restoredProjectorFactors_psd {k : ℕ} (D L : Matrix A A ℂ) (j : Fin k) (U : Matrix A A ℂ)
    (hD : D.PosSemidef) (hL : L.PosSemidef) (hU : U.PosSemidef) (i : Fin k) :
    (restoredProjectorFactors D L j U i).PosSemidef := by
  unfold restoredProjectorFactors
  split_ifs <;> assumption

theorem projector_trace_le_trace (P X : Matrix A A ℂ) (hP : P.IsHermitian) (hPi : P*P=P)
    (hX : X.PosSemidef) : (P*X).trace.re≤X.trace.re := by
  have e : (1-P)ᴴ*(1-P)=1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(show Pᴴ=P from hP)]
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hPi]
    simp
  have h : (1-P).PosSemidef := by
    rw [← e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have j := psd_product_trace_re_nonneg (1-P) X h hX
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re] at j
  linarith

/-- Actual restored ordinary first-party tensor projector: at most
one slot can carry the old O(t^-5) trace. All other costs are fixed. -/
theorem restored_lift_marginal_trace_bound {k : ℕ} (D L U : Matrix A A ℂ)
    (j : Fin k) (X : Matrix (A×B) (A×B) ℂ) (t K H C : ℝ)
    (hD : D.PosSemidef) (hL : L.PosSemidef) (hU : U.PosSemidef) (hX : X.PosSemidef)
    (ht : 0<t) (ht₁ : t≤1) (hK : 0≤K) (hH : 0≤H) (hC : 0≤C)
    (d : (D*bobMarginal X).trace.re≤K*t) (l : (L*bobMarginal X).trace.re≤H)
    (u : (U*bobMarginal X).trace.re≤C/t^5) :
    ((tensorProductMatrix (restoredProjectorFactors D L j U))*
      bobMarginal (partyTensorPower fun _ : Fin k => X)).trace.re≤(max K H)^(k-1)*(C/t^5) := by
  rw [trace_tensor_marginal_real _ _ (restoredProjectorFactors_psd D L j U hD hL hU) (fun _ => hX)]
  let f (i : Fin k) := ((restoredProjectorFactors D L j U i)*bobMarginal X).trace.re
  change (∏ i,f i)≤_
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ j)]
  have hx : (bobMarginal X).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd hX
  have hmax : ∀ i∈Finset.univ.erase j, f i≤max K H := by
    intro i hi
    have hij := Finset.ne_of_mem_erase hi
    have d' : (D*bobMarginal X).trace.re≤K := d.trans (by nlinarith)
    by_cases e : i<j
    · exact (by simpa [f,restoredProjectorFactors,hij,e] using d' : f i≤K).trans (le_max_left _ _)
    · exact (by simpa [f,restoredProjectorFactors,hij,e] using l : f i≤H).trans (le_max_right _ _)
  have hn (i : Fin k) : 0≤f i :=
    psd_product_trace_re_nonneg _ _ (restoredProjectorFactors_psd D L j U hD hL hU i) hx
  have e : (∏ i∈Finset.univ.erase j, f i)≤(max K H)^(k-1) := by
    calc
      _ ≤ ∏ _i∈Finset.univ.erase j, max K H := Finset.prod_le_prod (fun i _ => hn i) hmax
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  apply mul_le_mul e _ (hn j) (by positivity)
  simpa [f,restoredProjectorFactors] using u

#print axioms projector_trace_le_trace
#print axioms restored_lift_marginal_trace_bound
end
end LeanSuite.PPTSlot
