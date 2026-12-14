import Suite.FKSSamplingCapacityUnifiedWidth
import Suite.FKSSamplingCapacityAllFinalReducedWidths

namespace FKS
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5000000

variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- The exact recursive classifiers and final thinner on every atom returned by
the literal ordinary outer decomposition, with budgets for their actual boxes.
The two denominator witnesses may differ; the same polynomial dominates both. -/
theorem sampling_actual_tracked_basic_receivers (ed : E→Finset V) (q : E→ℚ) (n d shell : ℕ)
    (hn : 2≤n) (cols : List E) (verts : List V) (hCols : ∀ e,e∈cols)
    (hNd : cols.Nodup) (hV : ∀ v,v∈verts)
    (hE : Fintype.card E≤n) (hr : ∀ e,2≤(ed e).card∧(ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) (Atoms : List ((E→ℚ)×ℚ))
    (hAtoms : samplingExecFractionalDecomposeCached ed cols verts q=some Atoms) :
    ∀ a∈Atoms,
      let X := {e : E // 0<a.1 e}
      let ed' (e : X) := ed e.val
      let q' (e : X) := a.1 e.val
      let U := samplingTrackedOrdinaryWidth n (Fintype.card E) (Fintype.card V) d shell
      let N := samplingExplicitFuel n
      let B := samplingExplicitBitCap n
      let γ := samplingGammaRat n
      let α := samplingKappaRat n/(n:ℚ)
      (∃ D : ℕ,0<D ∧
        (∀ z∈samplingExecBasicScanAmounts n (n+1) V X ed' q',
          samplingRationalBitsBox ((2:ℤ)^U) z) ∧
        (∀ z∈samplingExecBasicRestoreAmounts n (n+1) V X ed' q',
          denominatorGrid (2^(B*N)*(D*samplingAllRankDen n)) z∧0≤z∧z≤1) ∧
        2^(B*N)*(D*samplingAllRankDen n)≤2^U ∧
        α.den*(2^(B*N)*(D*samplingAllRankDen n*γ.den))*(2*(n+1))≤2^U ∧
        samplingExecBasicReducedWidth n D (n+1) V X ed' q') ∧
      (∃ D : ℕ,0<D ∧ 2^(B*N)*(D*samplingAllRankDen n)≤2^U ∧
        samplingExecBasicFinalThinningWidth n D (n+1) V X ed' q') := by
  intro a ha
  obtain ⟨D,hD,hDb,hscan,hrestore,hred⟩ :=
    sampling_actual_decomposed_basic_work_width ed q n hn cols verts hCols hNd hV
      hE hr hq Atoms hAtoms a ha
  obtain ⟨D',hD',hD'b,hterminal⟩ :=
    sampling_actual_decomposed_basic_final_thinning_width ed q n hn cols verts hCols hNd hV
      hE hr hq Atoms hAtoms a ha
  obtain ⟨Hscan,Hred,Hrest⟩ := sampling_tracked_ordinary_basic_grid V E n d shell D hn hD hDb
  obtain ⟨_,_,Hlast⟩ := sampling_tracked_ordinary_basic_grid V E n d shell D' hn hD' hD'b
  refine ⟨⟨D,hD,?_,hrestore,Hrest,?_,hred⟩,⟨D',hD',Hlast,hterminal⟩⟩
  · intro z hz
    exact sampling_rat_box_mono _ (hscan z hz) (by exact_mod_cast Hscan)
  · rw [mul_comm]
    exact Hred

#print axioms sampling_actual_tracked_basic_receivers
end FKS
