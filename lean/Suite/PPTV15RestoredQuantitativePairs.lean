import Suite.PPTV15RestoredProjectorTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def restoredBobFactors {k : ℕ} (j : Fin k) (V : Matrix B B ℂ) (i : Fin k) :
    Matrix B B ℂ := if i=j then V else 1

/-- The complete ordinary lifted pair multiplies the actual local
ordinary cost by only a fixed factor; the terminal differs in every
slot and therefore gains the full exponent k. -/
theorem actual_restored_ordinary_pair {k : ℕ} (D L U : Matrix A A ℂ) (V : Matrix B B ℂ)
    (j : Fin k) (X : Matrix (A×B) (A×B) ℂ) (t K H C : ℝ) (N : ℕ)
    (hD : D.PosSemidef) (hL : L.PosSemidef) (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hX : X.PosSemidef) (ht : 0<t) (ht₁ : t≤1) (hK : 0≤K) (hH : 0≤H) (hC : 0≤C)
    (d : (D*bobMarginal X).trace.re≤K*t) (l : (L*bobMarginal X).trace.re≤H)
    (u : (((U ⊗ₖ V)*X).trace).re≤C*(t^N/t^4)) :
    (((tensorProductMatrix (restoredProjectorFactors D L j U) ⊗ₖ
      tensorProductMatrix (restoredBobFactors j V))*partyTensorPower (fun _ : Fin k => X)).trace).re
        ≤(max K H)^(k-1)*(C*(t^N/t^4)) := by
  classical
  let AA := restoredProjectorFactors D L j U
  let BB := restoredBobFactors j V
  let f (i : Fin k) := (((AA i) ⊗ₖ (BB i))*X).trace.re
  have hp (i : Fin k) : (BB i).PosSemidef := by
    by_cases e : i=j
    · simpa [BB,restoredBobFactors,e] using hV
    · simpa [BB,restoredBobFactors,e] using (Matrix.PosSemidef.one : (1:Matrix B B ℂ).PosSemidef)
  have h0 (i : Fin k) : 0≤(((AA i) ⊗ₖ (BB i))*X).trace :=
    psd_product_trace_complex_nonneg _ _ (kronecker_psd_explicit _ _
      (restoredProjectorFactors_psd D L j U hD hL hU i) (hp i)) hX
  change (((tensorProductMatrix AA ⊗ₖ tensorProductMatrix BB)*partyTensorPower (fun _ : Fin k => X)).trace).re≤_
  rw [paired_trace_real_factorization _ _ _ h0]
  change (∏ i,f i)≤_
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ j)]
  have hmax : ∀ i∈Finset.univ.erase j, f i≤max K H := by
    intro i hi
    have hij := Finset.ne_of_mem_erase hi
    have d' : (D*bobMarginal X).trace.re≤K := d.trans (by nlinarith)
    by_cases e : i<j
    · exact (by simpa [f,AA,BB,restoredProjectorFactors,restoredBobFactors,hij,e,trace_pair_identity_bobMarginal]
          using d' : f i≤K).trans (le_max_left _ _)
    · exact (by simpa [f,AA,BB,restoredProjectorFactors,restoredBobFactors,hij,e,trace_pair_identity_bobMarginal]
          using l : f i≤H).trans (le_max_right _ _)
  have hprod : (∏ i∈Finset.univ.erase j,f i)≤(max K H)^(k-1) := by
    calc
      _ ≤ ∏ _i∈Finset.univ.erase j,max K H := Finset.prod_le_prod
        (fun i _ => (Complex.nonneg_iff.mp (h0 i)).1) hmax
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  apply mul_le_mul hprod _ ((Complex.nonneg_iff.mp (h0 j)).1) (by positivity)
  simpa [f,AA,BB,restoredProjectorFactors,restoredBobFactors] using u

theorem actual_restored_terminal_pair (k : ℕ) (D : Matrix A A ℂ)
    (X : Matrix (A×B) (A×B) ℂ) (t K : ℝ)
    (hD : D.PosSemidef) (hX : X.PosSemidef) (d : (D*bobMarginal X).trace.re≤K*t) :
    (((tensorProductMatrix (fun _ : Fin k => D) ⊗ₖ tensorProductMatrix (fun _ : Fin k => (1:Matrix B B ℂ)))*
      partyTensorPower (fun _ : Fin k => X)).trace).re≤(K*t)^k := by
  apply (restored_terminal_pair_bound _ _ _
    (fun _ => psd_product_trace_complex_nonneg _ _ (kronecker_psd_explicit _ _ hD Matrix.PosSemidef.one) hX) K t
    (fun _ => by rwa [trace_pair_identity_bobMarginal])).trans
  simp

#print axioms actual_restored_ordinary_pair
#print axioms actual_restored_terminal_pair
end
end LeanSuite.PPTSlot
