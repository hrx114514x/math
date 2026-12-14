import Suite.FKSSamplingExecutableCompressedFairBudget
import Suite.FKSSamplingFairPolynomial

namespace FKS
open LeanSuite.SamplingRejection LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4100000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_compressed_fair_budget_polynomial :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧ ∀ (q : E→ℚ) (n : ℕ),2≤n→Fintype.card E≤n →
      2*((samplingFairGridBudget q V n+samplingCompressionPivotBits (Fintype.card E)*
        samplingOrdinarySizeBudget E n : ℕ):ℝ)*((Fintype.card E+1:ℕ):ℝ)
      ≤C*(samplingFairInputSize q V n:ℝ)^K := by
  obtain ⟨K,C,hC,hPoly⟩ :=
    sampling_ordinary_expected_bit_budget_polynomial (V:=V) (E:=E)
  refine ⟨K+3,73*C,by positivity,?_⟩
  intro q n hn hm
  let m := Fintype.card E
  let U := samplingOrdinarySizeBudget E n
  let G := samplingFairGridBudget q V n
  let P := samplingCompressionPivotBits m
  let A := (samplingFairInputSize q V n:ℝ)
  have hA1 : 1≤A := by
    unfold A samplingFairInputSize
    exact_mod_cast (show 1≤n+Fintype.card V+samplingInputDenBits q+1 by omega)
  have hmA : (m:ℝ)≤A := by
    unfold A samplingFairInputSize
    exact_mod_cast (show m≤n+Fintype.card V+samplingInputDenBits q+1 by unfold m; omega)
  have hG : m+1≤G := by
    unfold G samplingFairGridBudget
    have H : n+1≤2*(n+1)*(n+1) := by nlinarith only
    unfold m
    omega
  have hU : m+1≤U := by
    unfold U samplingOrdinarySizeBudget
    have H : m+1≤(m+1)*(1+samplingExplicitFuel n+n+n*n) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact H.trans (Nat.le_add_right _ _)
  have hGr : ((m+1:ℕ):ℝ)≤(G:ℝ) := by exact_mod_cast hG
  have hUr : ((m+1:ℕ):ℝ)≤(U:ℝ) := by exact_mod_cast hU
  have hP : (P:ℝ)≤72*A^3 := by
    unfold P samplingCompressionPivotBits
    push_cast
    have H₂ : (m:ℝ)+2≤3*A := by linarith only [hmA,hA1]
    have H₃ : (m:ℝ)+3≤4*A := by linarith only [hmA,hA1]
    have HH := mul_le_mul (mul_le_mul H₂ H₂ (by positivity) (by positivity)) H₃
      (by positivity) (by positivity)
    nlinarith only [HH]
  have hPA : (1:ℝ)+(P:ℝ)≤73*A^3 := by
    have H : (1:ℝ)≤A^3 := one_le_pow₀ hA1
    linarith only [hP,H]
  have hGG : 2*(G:ℝ)*((m+1:ℕ):ℝ)≤2*(G:ℝ)*(U:ℝ) :=
    mul_le_mul_of_nonneg_left hUr (by positivity)
  have hPP : 2*(P:ℝ)*(U:ℝ)*((m+1:ℕ):ℝ)≤2*(P:ℝ)*(U:ℝ)*(G:ℝ) :=
    mul_le_mul_of_nonneg_left hGr (by positivity)
  have hpoly : 2*(G:ℝ)*(U:ℝ)≤C*A^K := hPoly q n hn hm
  push_cast
  change 2*((G:ℝ)+(P:ℝ)*(U:ℝ))*((m:ℝ)+1)≤73*C*A^(K+3)
  calc
    _ ≤ (1+(P:ℝ))*(2*(G:ℝ)*(U:ℝ)) := by
      push_cast at hGG hPP
      nlinarith only [hGG,hPP]
    _ ≤ (73*A^3)*(C*A^K) := mul_le_mul hPA hpoly (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- The computed compressed law consumes polynomially many expected
fair bits in the incidence/count and rational-input bit-size budget. -/
theorem ordinary_exec_compressed_fair_bits_polynomial :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧
      ∀ (ed : E→Finset V) (q : E→ℚ) (n : ℕ) (verts : List V),
      2≤n → (∀ v,v∈verts) → Fintype.card E≤n →
      (∀ e,1≤(ed e).card ∧ (ed e).card≤n) → Feasible ed (fun e=>(q e:ℝ)) →
      ∃ (L : List (SamplingAtom E)) (G : ℕ),
        samplingExecOrdinaryCompressed ed q n verts=some (L,G) ∧
        SamplingListProbability ed L ∧ L.length≤Fintype.card E+1 ∧
        (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
        let A := samplingTicketSize L
        ((Nat.clog 2 A:ℕ):ℝ)*(∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)
          ≤C*(samplingFairInputSize q V n:ℝ)^K := by
  obtain ⟨K,C,hC,hB⟩ := sampling_compressed_fair_budget_polynomial (V:=V) (E:=E)
  refine ⟨K,C,hC,?_⟩
  intro ed q n verts hn hVerts hE hr hq
  obtain ⟨L,G,hRun,hL,hSize,hMarg,_,_,_,_,hBits⟩ :=
    ordinary_exec_compressed_fair_bits_finite_budget ed q n hn verts hVerts hE hr hq
  exact ⟨L,G,hRun,hL,hSize,hMarg,hBits.trans (hB q n hn hE)⟩

#print axioms ordinary_exec_compressed_fair_bits_polynomial
end FKS
