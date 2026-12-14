import Suite.FKSSamplingExecutableCompressionStep
import Suite.FKSSamplingExecutableOrdinary

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4900000
section
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Compress only the first m+2 indicators; keep the untouched suffix
in its original order. -/
def samplingExecCompressPrefix (cols : List E) (L : List (SamplingAtom E)) :
    Option (List (SamplingAtom E)×ℕ) :=
  (samplingExecCompressOnce cols (L.take (Fintype.card E+2))).map
    (fun p=>(p.1++L.drop (Fintype.card E+2),p.2))

theorem sampling_exec_compress_prefix_correct (cols : List E) (hCols : ∀ e,e∈cols)
    (ed : E→Finset V) (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
    (hn : Fintype.card E+1<L.length) :
    ∃ (R : List (SamplingAtom E)) (p : ℕ),
      samplingExecCompressPrefix cols L=some (R,p) ∧
      0<p ∧ R.length<L.length ∧ SamplingListProbability ed R ∧
      (∀ e,listSampleMarginal e R=listSampleMarginal e L) ∧
      ∀ D,(∀ a∈L,denominatorGrid D a.1)→∀ a∈R,denominatorGrid (D*p) a.1 := by
  let k := Fintype.card E+2
  let A := L.take k
  let B := L.drop k
  have hAB : A++B=L := List.take_append_drop k L
  have hA : admissible (Matching ed) A := fun a ha=>hL.1 a (hAB ▸ List.mem_append_left _ ha)
  have hB (a : SamplingAtom E) (ha : a∈B) : a∈L := hAB ▸ List.mem_append_right _ ha
  have hLen : A.length=k := by
    unfold A
    rw [List.length_take,Nat.min_eq_left (by unfold k; omega)]
  obtain ⟨P,p,hRun,hp,hLess,hP,hTotal,hMarg,hGrid⟩ :=
    sampling_exec_compress_once_correct cols hCols ed A hA (by rw [hLen]; unfold k; omega)
  refine ⟨P++B,p,?_,hp,?_,⟨?_,?_⟩,?_,?_⟩
  · change (samplingExecCompressOnce cols A).map _=_
    rw [hRun]
    rfl
  · rw [List.length_append,← hAB,List.length_append]
    omega
  · intro a ha
    rcases List.mem_append.mp ha with HA|HB
    · exact hP a HA
    · exact hL.1 a (hB a HB)
  · change total (P++B)=1
    rw [total_concat,hTotal,← total_concat,hAB]
    exact hL.2
  · intro e
    change LeanSuite.SamplingThinning.marginal e (P++B)=LeanSuite.SamplingThinning.marginal e L
    rw [marginal_concat]
    change listSampleMarginal e P+listSampleMarginal e B=listSampleMarginal e L
    rw [hMarg]
    have HH := marginal_concat e A B
    rw [hAB] at HH
    exact HH.symm
  · intro D hD a ha
    rcases List.mem_append.mp ha with HA|HB
    · exact hGrid D (fun z hz=>hD z (hAB ▸ List.mem_append_left _ hz)) a HA
    · exact denominatorGrid_multiple (Nat.dvd_mul_right _ _) (hD a (hB a HB))

def samplingExecCompress (cols : List E) :
    ℕ → List (SamplingAtom E) → Option (List (SamplingAtom E)×ℕ)
  | 0,_ => none
  | n+1,L =>
    if L.length≤Fintype.card E+1 then some (L,1)
    else do
      let (R,p) ← samplingExecCompressPrefix cols L
      let (S,q) ← samplingExecCompress cols n R
      return (S,p*q)

theorem sampling_exec_compress_correct (cols : List E) (hCols : ∀ e,e∈cols)
    (ed : E→Finset V) (n : ℕ) (L : List (SamplingAtom E))
    (hL : SamplingListProbability ed L) (hn : L.length<n) :
    ∃ (R : List (SamplingAtom E)) (C : ℕ), samplingExecCompress cols n L=some (R,C) ∧
      0<C ∧ R.length≤Fintype.card E+1 ∧ SamplingListProbability ed R ∧
      (∀ e,listSampleMarginal e R=listSampleMarginal e L) ∧
      ∀ D,(∀ a∈L,denominatorGrid D a.1)→∀ a∈R,denominatorGrid (D*C) a.1 := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    by_cases H : L.length≤Fintype.card E+1
    · refine ⟨L,1,by simp [samplingExecCompress,H],by decide,H,hL,fun _=>rfl,?_⟩
      intro D H a ha
      simpa using H a ha
    · obtain ⟨R,p,hR,hp,hLen,hRL,hMarg,hGrid⟩ :=
        sampling_exec_compress_prefix_correct cols hCols ed L hL (by omega)
      obtain ⟨S,q,hS,hq,hSize,hSL,hMS,hGS⟩ := ih R hRL (by omega)
      refine ⟨S,p*q,?_,Nat.mul_pos hp hq,hSize,hSL,fun e=>(hMS e).trans (hMarg e),?_⟩
      · simp only [samplingExecCompress,if_neg H,hR]
        change Option.bind (samplingExecCompress cols n R) _=_
        rw [hS]
        rfl
      · intro D HD a ha
        have HH := hGS (D*p) (hGrid D HD) a ha
        rwa [Nat.mul_assoc] at HH

end

variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Executable explicit rational distribution of support at most m+1. -/
def samplingExecOrdinaryCompressed (ed : E→Finset V) (q : E→ℚ) (n : ℕ) (verts : List V) :
    Option (List (SamplingAtom E)×ℕ) := do
  let L ← samplingExecOrdinary ed q n verts
  let positive := L.filter (fun p=>0<p.1)
  samplingExecCompress ((Finset.univ : Finset E).sort (·≤·)) (positive.length+1) positive

/-- End-to-end deterministic executable exact ordinary rational sampler,
including actual affine recompression of its computed list. Grid D is
the input/iteration grid of the uncompressed law, while C is the
literal product of positive integral pivots selected by compression. -/
theorem sampling_exec_ordinary_compressed_correct (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (hn : 2≤n) (verts : List V) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n)
    (hr : ∀ e,1≤(ed e).card ∧ (ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    ∃ (L : List (SamplingAtom E)) (C D : ℕ),
      samplingExecOrdinaryCompressed ed q n verts=some (L,C) ∧
      SamplingListProbability ed L ∧
      L.length≤Fintype.card E+1 ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      0<C ∧ 0<D ∧ ∀ a∈L,denominatorGrid (D*C) a.1 := by
  obtain ⟨R,D,hRun,hR,_,hMarg,hD,_,hGrid⟩ := sampling_exec_ordinary_correct
    ed q n hn verts hVerts hE hr hq
  let cols := (Finset.univ : Finset E).sort (·≤·)
  let P := R.filter (fun p=>0<p.1)
  obtain ⟨hTot,hM⟩ := sampling_filter_positive_preserves R (fun a ha=>(hR.1 a ha).1)
  have hP : SamplingListProbability ed P :=
    ⟨fun a ha=>hR.1 a (List.mem_filter.mp ha).1,hTot.trans hR.2⟩
  obtain ⟨S,C,hS,hC,hLen,hSL,hMS,hGS⟩ := sampling_exec_compress_correct cols
    (by intro e; simp [cols]) ed (P.length+1) P hP (by omega)
  refine ⟨S,C,D,?_,hSL,hLen,fun e=>(hMS e).trans ((hM e).trans (hMarg e)),hC,hD,?_⟩
  · unfold samplingExecOrdinaryCompressed
    rw [hRun]
    exact hS
  · exact hGS D (fun a ha=>hGrid a (List.mem_filter.mp ha).1)

#print axioms sampling_exec_ordinary_compressed_correct
end FKS
