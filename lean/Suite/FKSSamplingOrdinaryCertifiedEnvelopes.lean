import Suite.FKSSamplingOrdinaryFullCharge

namespace FKS
open LeanSuite.SamplingRejection LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- A single end-to-end statement about the same returned law:
exact original marginals, m+1 compact support, deterministic scalar
and tracked incidence-query charge, and polynomial expected fair entropy. -/
theorem sampling_exec_ordinary_certified_resource_envelopes :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧
      ∀ (ed : E→Finset V) (q : E→ℚ) (n : ℕ) (verts : List V),
      2≤n → (∀ v,v∈verts) → Fintype.card E≤n →
      (∀ e,1≤(ed e).card ∧ (ed e).card≤n) → Feasible ed (fun e=>(q e:ℝ)) →
      let m := Fintype.card E
      let k := Fintype.card {e : E // 2≤(ed e).card}
      let S := samplingOrdinarySizeBudget E n
      let T := samplingExecOrdinaryCharged ed q n verts
      ∃ (L : List (SamplingAtom E)) (G : ℕ),
        T.1=some (L,G) ∧ SamplingListProbability ed L ∧ L.length≤m+1 ∧
        (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
        (let A := samplingTicketSize L
         ((Nat.clog 2 A:ℕ):ℝ)*(∑' j : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^j)
          ≤C*(samplingFairInputSize q V n:ℝ)^K) ∧
        T.2.1 ≤
          (k+1)*((k+1)*(k*samplingGaussianLevelBudget (k+verts.length) k k))+
          samplingDecomposeExtraEnvelope k (k+verts.length)+(k+1)*samplingBasicRatEnvelope n+
          S+m*(2*S+1)+(S+1)*((m+2)*samplingGaussianLevelBudget (m+1) (m+2) (m+2))+
          samplingCompressionExtraEnvelope m S ∧
        T.2.2 ≤ (k+1)*samplingBasicQueryEnvelope n (Fintype.card V+n)+
          m*m*(S+1)+(S+1)*(m+2)*(m+1) := by
  obtain ⟨K,C,hC,hFair⟩ := ordinary_exec_cached_compressed_fair_bits_polynomial (V:=V) (E:=E)
  refine ⟨K,C,hC,?_⟩
  intro ed q n verts hn hV hE hr hq m k S T
  obtain ⟨L,G,hRun,hLaw,hSize,hMarg,hExpected⟩ := hFair ed q n verts hn hV hE hr hq
  let B := sampling_exec_ordinary_charged_budget ed q n hn verts hV hE hr hq
  exact ⟨L,G,(sampling_exec_ordinary_charged_result ed q n verts).trans hRun,hLaw,hSize,hMarg,
    hExpected,B.1,B.2⟩

#print axioms sampling_exec_ordinary_certified_resource_envelopes
end FKS
