import Suite.FKSSamplingCapacityCompressStep
import Suite.FKSSamplingExecutableCompression

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5200000
variable {E : Type} [DecidableEq E] [Fintype E]

abbrev CapSamplingListProbability (ok : Finset E→Prop) (L : List (SamplingAtom E)) : Prop :=
  admissible ok L ∧ total L=1

theorem cap_sampling_exec_compress_prefix_correct (cols : List E) (hCols : ∀ e,e∈cols)
    (ok : Finset E→Prop) (L : List (SamplingAtom E)) (hL : CapSamplingListProbability ok L)
    (hn : Fintype.card E+1<L.length) :
    ∃ (R : List (SamplingAtom E)) (p : ℕ),
      samplingExecCompressPrefix cols L=some (R,p) ∧
      0<p ∧ R.length<L.length ∧ CapSamplingListProbability ok R ∧
      (∀ e,listSampleMarginal e R=listSampleMarginal e L) ∧
      ∀ D,(∀ a∈L,denominatorGrid D a.1)→∀ a∈R,denominatorGrid (D*p) a.1 := by
  let k := Fintype.card E+2
  let A := L.take k
  let B := L.drop k
  have hAB : A++B=L := List.take_append_drop k L
  have hA : admissible ok A := fun a ha=>hL.1 a (hAB ▸ List.mem_append_left _ ha)
  have hB (a : SamplingAtom E) (ha : a∈B) : a∈L := hAB ▸ List.mem_append_right _ ha
  have hLen : A.length=k := by
    unfold A
    rw [List.length_take,Nat.min_eq_left (by unfold k; omega)]
  obtain ⟨P,p,hRun,hp,hLess,hP,hTotal,hMarg,hGrid⟩ :=
    cap_sampling_exec_compress_once_correct cols hCols ok A hA (by rw [hLen]; unfold k; omega)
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

theorem cap_sampling_exec_compress_correct (cols : List E) (hCols : ∀ e,e∈cols)
    (ok : Finset E→Prop) (n : ℕ) (L : List (SamplingAtom E))
    (hL : CapSamplingListProbability ok L) (hn : L.length<n) :
    ∃ (R : List (SamplingAtom E)) (C : ℕ), samplingExecCompress cols n L=some (R,C) ∧
      0<C ∧ R.length≤Fintype.card E+1 ∧ CapSamplingListProbability ok R ∧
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
        cap_sampling_exec_compress_prefix_correct cols hCols ok L hL (by omega)
      obtain ⟨S,q,hS,hq,hSize,hSL,hMS,hGS⟩ := ih R hRL (by omega)
      refine ⟨S,p*q,?_,Nat.mul_pos hp hq,hSize,hSL,fun e=>(hMS e).trans (hMarg e),?_⟩
      · simp only [samplingExecCompress,if_neg H,hR]
        change Option.bind (samplingExecCompress cols n R) _=_
        rw [hS]
        rfl
      · intro D HD a ha
        have HH := hGS (D*p) (hGrid D HD) a ha
        rwa [Nat.mul_assoc] at HH

#print axioms cap_sampling_exec_compress_correct
end FKS
