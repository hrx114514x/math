import Suite.FKSSamplingExecutableCompressionBits
import Suite.FKSSamplingGaussianCachedCompression

namespace FKS
open LeanSuite.SamplingThinning
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Every actual cached compression list, before each next circuit. -/
def samplingExecCompressionRoots (cols : List E) : ℕ→List (SamplingAtom E)→List (List (SamplingAtom E))
  | 0,L => [L]
  | n+1,L => L::(if L.length≤Fintype.card E+1 then [] else
    match samplingExecCompressPrefixCached cols L with
    | none => []
    | some (R,_) => samplingExecCompressionRoots cols n R)

theorem sampling_exec_compression_roots_grid (cols : List E) (hCols : ∀ e,e∈cols)
    (ed : E→Finset V) (n : ℕ) (L : List (SamplingAtom E)) (D : ℕ)
    (hL : SamplingListProbability ed L) (hD : 0<D) (hn : L.length<n)
    (hGrid : ∀ a∈L,denominatorGrid D a.1) :
    ∀ R∈samplingExecCompressionRoots cols n L,
      SamplingListProbability ed R ∧
        ∃ C : ℕ, 0<C ∧ C≤samplingCircuitPivotBound (Fintype.card E)^L.length ∧
          ∀ a∈R,denominatorGrid (D*C) a.1 := by
  let B := samplingCircuitPivotBound (Fintype.card E)
  have hB : 1≤B := sampling_circuit_pivot_bound_pos _
  induction n generalizing L D with
  | zero => omega
  | succ n ih =>
    have hCur : ∀ a∈L,denominatorGrid (D*1) a.1 := by simpa only [mul_one] using hGrid
    intro R hR
    by_cases H : L.length≤Fintype.card E+1
    · have hRL : R=L := by simpa [samplingExecCompressionRoots,H] using hR
      subst R
      exact ⟨hL,1,by decide,one_le_pow₀ hB,hCur⟩
    obtain ⟨P,p,hP,hp,hLen,hLaw,_,hPG⟩ :=
      sampling_exec_compress_prefix_correct cols hCols ed L hL (by omega)
    have hpB := sampling_exec_compress_prefix_pivot_bound cols hCols L P p (by omega) hP
    have hPC : samplingExecCompressPrefixCached cols L=some (P,p) :=
      (sampling_exec_compress_prefix_cached_eq _ _).trans hP
    have HR : R=L ∨ R∈samplingExecCompressionRoots cols n P := by
      simpa only [samplingExecCompressionRoots,H,if_false,hPC,List.mem_cons] using hR
    rcases HR with rfl|HR
    · exact ⟨hL,1,by decide,one_le_pow₀ hB,hCur⟩
    obtain ⟨hLawR,c,hc,hcB,hRG⟩ :=
      ih P (D*p) hLaw (Nat.mul_pos hD hp) (by omega) (hPG D hGrid) R HR
    refine ⟨hLawR,p*c,Nat.mul_pos hp hc,?_,?_⟩
    · calc
        _ ≤ B*B^P.length := Nat.mul_le_mul hpB hcB
        _ = B^(P.length+1) := by rw [pow_succ,mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right hB (by omega)
    · simpa only [Nat.mul_assoc] using hRG

#print axioms sampling_exec_compression_roots_grid
end FKS
