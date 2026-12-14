import Suite.FKSSamplingGaussianCachedDecomposition
import Suite.FKSSamplingGaussianCachedCompression
import Suite.FKSSamplingExecutableCompressedFairPolynomial

namespace FKS
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4400000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Ordinary exact sampler with materialized null-solver and boundary
coordinates at the actual fractional decomposition call site. -/
def samplingExecOrdinaryCached (ed : E→Finset V) (q : E→ℚ) (n : ℕ) (verts : List V) :
    Option (List (SamplingAtom E)) :=
  let X := {e : E // 2≤(ed e).card}
  let ed' (e : X) := ed e.val
  let q' (e : X) := q e.val
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  do
    let A ← samplingExecFractionalDecomposeCached ed' (samplingOrdinaryBigCols ed) verts q'
    let B ← samplingExecSpliceLists ed' n A
    return samplingRestoreSingletons ed q (samplingOrdinarySingletonOrder ed)
      (samplingLiftList f (samplingSpliceLists B))

theorem sampling_exec_ordinary_cached_eq (ed : E→Finset V) (q : E→ℚ) (n : ℕ)
    (verts : List V) :
    samplingExecOrdinaryCached ed q n verts=samplingExecOrdinary ed q n verts := by
  let X := {e : E // 2≤(ed e).card}
  have hCols (e : X) : e∈samplingOrdinaryBigCols ed := by simp [samplingOrdinaryBigCols]
  simp only [samplingExecOrdinaryCached,samplingExecOrdinary,
    sampling_exec_fractional_decompose_cached_eq _ _ hCols]

def samplingExecOrdinaryCompressedCached (ed : E→Finset V) (q : E→ℚ) (n : ℕ)
    (verts : List V) : Option (List (SamplingAtom E)×ℕ) := do
  let L ← samplingExecOrdinaryCached ed q n verts
  let positive := L.filter (fun p=>0<p.1)
  samplingExecCompressCached ((Finset.univ : Finset E).sort (·≤·)) (positive.length+1) positive

theorem sampling_exec_ordinary_compressed_cached_eq (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (verts : List V) :
    samplingExecOrdinaryCompressedCached ed q n verts=samplingExecOrdinaryCompressed ed q n verts := by
  simp only [samplingExecOrdinaryCompressedCached,samplingExecOrdinaryCompressed,
    sampling_exec_ordinary_cached_eq,sampling_exec_compress_cached_eq]

/-- The exact computed law, support and polynomial fair-bit theorem
continue to hold for the executable with both Gaussian sites cached. -/
theorem ordinary_exec_cached_compressed_fair_bits_polynomial :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧
      ∀ (ed : E→Finset V) (q : E→ℚ) (n : ℕ) (verts : List V),
      2≤n → (∀ v,v∈verts) → Fintype.card E≤n →
      (∀ e,1≤(ed e).card ∧ (ed e).card≤n) → Feasible ed (fun e=>(q e:ℝ)) →
      ∃ (L : List (SamplingAtom E)) (G : ℕ),
        samplingExecOrdinaryCompressedCached ed q n verts=some (L,G) ∧
        SamplingListProbability ed L ∧ L.length≤Fintype.card E+1 ∧
        (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
        let A := samplingTicketSize L
        ((Nat.clog 2 A:ℕ):ℝ)*(∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)
          ≤C*(samplingFairInputSize q V n:ℝ)^K := by
  simpa only [sampling_exec_ordinary_compressed_cached_eq] using
    (ordinary_exec_compressed_fair_bits_polynomial (V:=V) (E:=E))

#print axioms sampling_exec_ordinary_compressed_cached_eq
#print axioms ordinary_exec_cached_compressed_fair_bits_polynomial
end FKS
