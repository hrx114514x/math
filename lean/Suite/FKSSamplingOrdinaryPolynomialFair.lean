import Suite.FKSSamplingFairPolynomial

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingRejection
set_option maxHeartbeats 2350000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- The executable ordinary solver and its exact ticket allocator
have the claimed uniform polynomial number of *drawn random bits*.
This is distinct from a count of bit operations needed to construct
or compress the law. -/
theorem ordinary_exec_exact_with_polynomial_drawn_bits :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧ ∀ (ed : E→Finset V) (q : E→ℚ)
      (n : ℕ),2≤n → ∀ verts : List V, (∀ v,v∈verts) →
      Fintype.card E≤n → (∀ e,1≤(ed e).card ∧ (ed e).card≤n) →
      Feasible ed (fun e=>(q e:ℝ)) →
      ∃ L : List (SamplingAtom E),
        samplingExecOrdinary ed q n verts=some L ∧ SamplingListProbability ed L ∧
        (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
        let w := L.map Prod.fst
        let A := commonDen w
        (∀ (i : ℕ) (hi : i<w.length) (hi' : i<(allocate w).length),
          (∑' k : ℕ, ((roundSize A-A:ℕ):ℝ)^k *
              ((allocate w).get ⟨i,hi'⟩:ℝ)/(roundSize A:ℝ)^(k+1))
            =(w.get ⟨i,hi⟩:ℝ)) ∧
        ((Nat.clog 2 A:ℕ):ℝ)*(∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)
          ≤ C*(samplingFairInputSize q V n:ℝ)^K := by
  obtain ⟨K,C,hC,H⟩ := sampling_ordinary_expected_bit_budget_polynomial (V:=V) (E:=E)
  refine ⟨K,C,hC,?_⟩
  intro ed q n hn verts hVerts hE hr hq
  obtain ⟨L,hRun,hLaw,hExact,hBits⟩ :=
    ordinary_exec_fair_bits_finite_budget ed q n hn verts hVerts hE hr hq
  obtain ⟨L',_,hRun',_,_,hTicket,_⟩ :=
    ordinary_exec_fair_sampler_handoff ed q n hn verts hVerts hE hr hq
  have hEq : L'=L := Option.some.inj (hRun'.symm.trans hRun)
  subst L'
  exact ⟨L,hRun,hLaw,hExact,hTicket,hBits.trans (H q n hn hE)⟩

#print axioms ordinary_exec_exact_with_polynomial_drawn_bits
end
end FKS
