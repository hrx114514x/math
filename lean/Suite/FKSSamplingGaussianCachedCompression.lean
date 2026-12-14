import Suite.FKSSamplingGaussianCached
import Suite.FKSSamplingExecutableCompression

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
section
variable {E : Type} [DecidableEq E] [Fintype E]

def samplingExecCircuitCached {k : ℕ} (cols : List E) (M : Fin k→Finset E) : Option (Fin k→ℚ) :=
  (samplingExecNullCached (List.finRange k) (List.finRange k)
    ((fun _ : Fin k=>(1:ℚ))::cols.map (fun e j=>if e∈M j then 1 else 0))).1

theorem sampling_exec_circuit_cached_eq {k : ℕ} (cols : List E) (M : Fin k→Finset E) :
    samplingExecCircuitCached cols M=samplingExecCircuit cols M :=
  sampling_exec_null_cached_eq _ _ List.mem_finRange _

def samplingExecCompressOnceCached (cols : List E) (L : List (SamplingAtom E)) :
    Option (List (SamplingAtom E)×ℕ) :=
  let M (j : Fin L.length) := (L.get j).2
  let w (j : Fin L.length) := (L.get j).1
  do
    let d ← samplingExecCircuitCached cols M
    let u := samplingIntegralCircuit d
    let p ← samplingOrderedMin (samplingCircuitCandidates w u)
    let A := List.ofFn (fun j=>(w j-p.2*(u j:ℚ),M j))
    return (A.filter (fun a=>0<a.1),(u p.1).toNat)

theorem sampling_exec_compress_once_cached_eq (cols : List E) (L : List (SamplingAtom E)) :
    samplingExecCompressOnceCached cols L=samplingExecCompressOnce cols L := by
  simp only [samplingExecCompressOnceCached,samplingExecCompressOnce,sampling_exec_circuit_cached_eq]

def samplingExecCompressPrefixCached (cols : List E) (L : List (SamplingAtom E)) :
    Option (List (SamplingAtom E)×ℕ) :=
  (samplingExecCompressOnceCached cols (L.take (Fintype.card E+2))).map
    (fun p=>(p.1++L.drop (Fintype.card E+2),p.2))

theorem sampling_exec_compress_prefix_cached_eq (cols : List E) (L : List (SamplingAtom E)) :
    samplingExecCompressPrefixCached cols L=samplingExecCompressPrefix cols L := by
  simp only [samplingExecCompressPrefixCached,samplingExecCompressPrefix,sampling_exec_compress_once_cached_eq]

def samplingExecCompressCached (cols : List E) :
    ℕ→List (SamplingAtom E)→Option (List (SamplingAtom E)×ℕ)
  | 0,_ => none
  | n+1,L =>
    if L.length≤Fintype.card E+1 then some (L,1)
    else do
      let (R,p) ← samplingExecCompressPrefixCached cols L
      let (S,q) ← samplingExecCompressCached cols n R
      return (S,p*q)

theorem sampling_exec_compress_cached_eq (cols : List E) (n : ℕ) (L : List (SamplingAtom E)) :
    samplingExecCompressCached cols n L=samplingExecCompress cols n L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    simp only [samplingExecCompressCached,samplingExecCompress,sampling_exec_compress_prefix_cached_eq,ih]

#print axioms sampling_exec_compress_cached_eq
end
end FKS
