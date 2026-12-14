import Suite.FKSSamplingExecutableCircuitInt
import Suite.FKSSamplingAffineGridStep
import Suite.FKSSamplingActualIteration

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5200000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def samplingCircuitCandidates {k : ℕ} (w : Fin k→ℚ) (u : Fin k→ℤ) : List (Fin k×ℚ) :=
  (List.finRange k).filterMap (fun i=>if 0<u i then some (i,w i/(u i:ℚ)) else none)

def samplingExecCompressOnce (cols : List E) (L : List (SamplingAtom E)) :
    Option (List (SamplingAtom E)×ℕ) :=
  let M (j : Fin L.length) := (L.get j).2
  let w (j : Fin L.length) := (L.get j).1
  do
    let d ← samplingExecCircuit cols M
    let u := samplingIntegralCircuit d
    let p ← samplingOrderedMin (samplingCircuitCandidates w u)
    let A := List.ofFn (fun j=>(w j-p.2*(u j:ℚ),M j))
    return (A.filter (fun a=>0<a.1),(u p.1).toNat)

private theorem circuit_candidate_mem {k : ℕ} (w : Fin k→ℚ) (u : Fin k→ℤ) (i : Fin k) (t : ℚ) :
    (i,t)∈samplingCircuitCandidates w u ↔ 0<u i ∧ t=w i/(u i:ℚ) := by
  unfold samplingCircuitCandidates
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j,_,hJ⟩
    split at hJ
    · rename_i hPos
      have H := Option.some.inj hJ
      have hI := congrArg Prod.fst H
      change j=i at hI
      subst j
      exact ⟨hPos,(congrArg Prod.snd H).symm⟩
    · contradiction
  · rintro ⟨hi,rfl⟩
    exact ⟨i,List.mem_finRange i,by simp [hi]⟩

private theorem total_ofFn {k : ℕ} (a : Fin k→SamplingAtom E) :
    total (List.ofFn a)=∑ i,(a i).1 := by
  have H (L : List (SamplingAtom E)) : total L=(L.map Prod.fst).sum := by
    induction L with
    | nil => rfl
    | cons p L ih => simp [total,ih]
  rw [H,List.map_ofFn,List.sum_ofFn]
  rfl

private theorem marginal_ofFn {k : ℕ} (a : Fin k→SamplingAtom E) (e : E) :
    listSampleMarginal e (List.ofFn a)=∑ i,if e∈(a i).2 then (a i).1 else 0 := by
  have H (L : List (SamplingAtom E)) :
      listSampleMarginal e L=(L.map fun p=>if e∈p.2 then p.1 else 0).sum := by
    induction L with
    | nil => rfl
    | cons p L ih =>
      change (if e∈p.2 then p.1 else 0)+listSampleMarginal e L=_
      rw [ih]
      rfl
  rw [H,List.map_ofFn,List.sum_ofFn]
  rfl

theorem sampling_filter_positive_preserves (L : List (SamplingAtom E))
    (h : ∀ a∈L,0≤a.1) :
    total (L.filter (fun p=>0<p.1))=total L ∧
      ∀ e,listSampleMarginal e (L.filter (fun p=>0<p.1))=listSampleMarginal e L := by
  induction L with
  | nil => exact ⟨rfl,fun _=>rfl⟩
  | cons p L ih =>
    have H := ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    by_cases hP : 0<p.1
    · simp only [List.filter_cons,decide_eq_true_eq.mpr hP,if_true]
      refine ⟨by simp [total,H.1],fun e=>?_⟩
      change (if e∈p.2 then p.1 else 0)+listSampleMarginal e (L.filter (fun p=>0<p.1))=
        (if e∈p.2 then p.1 else 0)+listSampleMarginal e L
      rw [H.2]
    · have hp : p.1=0 := le_antisymm (le_of_not_gt hP) (h p List.mem_cons_self)
      simp only [List.filter_cons,decide_eq_false_iff_not.mpr hP,if_false]
      refine ⟨by simp [total,H.1,hp],fun e=>?_⟩
      change listSampleMarginal e (L.filter (fun p=>0<p.1))=
        (if e∈p.2 then p.1 else 0)+listSampleMarginal e L
      rw [H.2,hp]
      simp

/-- The executable Gaussian-circuit elimination removes at least one
atom, preserves all marginals and adds exactly one integral pivot
factor to the common denominator grid. -/
theorem sampling_exec_compress_once_correct (cols : List E) (hCols : ∀ e,e∈cols)
    (ed : E→Finset V) (L : List (SamplingAtom E))
    (hL : admissible (Matching ed) L) (hn : Fintype.card E+1<L.length) :
    ∃ (R : List (SamplingAtom E)) (p : ℕ),
      samplingExecCompressOnce cols L=some (R,p) ∧
      0<p ∧ R.length<L.length ∧ admissible (Matching ed) R ∧ total R=total L ∧
      (∀ e,listSampleMarginal e R=listSampleMarginal e L) ∧
      ∀ D,(∀ a∈L,denominatorGrid D a.1)→∀ a∈R,denominatorGrid (D*p) a.1 := by
  classical
  let M (j : Fin L.length) := (L.get j).2
  let w (j : Fin L.length) := (L.get j).1
  obtain ⟨d,hD,_,hDpos,hDSum,hDM⟩ := sampling_exec_circuit_correct cols hCols M hn
  let u := samplingIntegralCircuit d
  obtain ⟨hPos,hSum,hM⟩ := sampling_integral_circuit_preserves M d hDpos hDSum hDM
  let Candidates := samplingCircuitCandidates w u
  cases H : samplingOrderedMin Candidates with
  | none =>
    obtain ⟨i,hi⟩ := hPos
    have hC := (circuit_candidate_mem w u i (w i/(u i:ℚ))).mpr ⟨hi,rfl⟩
    change (i,w i/(u i:ℚ))∈Candidates at hC
    rw [(sampling_ordered_min_none Candidates).mp H] at hC
    exact (List.not_mem_nil hC).elim
  | some a =>
    rcases a with ⟨i,θ⟩
    obtain ⟨hI,hMin⟩ := sampling_ordered_min_sound Candidates (i,θ) H
    obtain ⟨hi,hθ⟩ := (circuit_candidate_mem w u i θ).mp hI
    have hiQ : (0:ℚ)<u i := by exact_mod_cast hi
    have hw (j : Fin L.length) : 0≤w j := (hL (L.get j) (List.get_mem _ _)).1
    have hθ₀ : 0≤θ := hθ.symm ▸ div_nonneg (hw i) hiQ.le
    let v (j : Fin L.length) := w j-θ*(u j:ℚ)
    let A := List.ofFn (fun j=>(v j,M j))
    let R := A.filter (fun a=>0<a.1)
    have hV (j : Fin L.length) : 0≤v j := by
      apply sub_nonneg.mpr
      by_cases hj : 0<u j
      · have HJ : (0:ℚ)<u j := by exact_mod_cast hj
        exact (le_div_iff₀ HJ).mp (hMin _ ((circuit_candidate_mem w u j _).mpr ⟨hj,rfl⟩))
      · have HJ : (u j:ℚ)≤0 := by exact_mod_cast (le_of_not_gt hj)
        exact (mul_nonpos_of_nonneg_of_nonpos hθ₀ HJ).trans (hw j)
    have hb : v i=0 := by unfold v; rw [hθ,div_mul_cancel₀ _ hiQ.ne',sub_self]
    have hTot : (∑ j,v j)=∑ j,w j := by
      unfold v
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hSum,mul_zero,sub_zero]
    have hMM (e : E) : (∑ j,if e∈M j then v j else 0) = ∑ j,if e∈M j then w j else 0 := by
      have H' (j : Fin L.length) :
          (if e∈M j then v j else 0)=
            (if e∈M j then w j else 0)-θ*(if e∈M j then (u j:ℚ) else 0) := by
        by_cases hj : e∈M j <;> simp [hj,v]
      simp_rw [H']
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hM e,mul_zero,sub_zero]
    have HP := sampling_filter_positive_preserves A (fun a ha=>by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact hV j)
    have hAL : A.length=L.length := List.length_ofFn
    have hShort : R.length<A.length := (List.length_filter_lt_length_iff_exists).mpr
      ⟨(v i,M i),List.mem_ofFn.mpr ⟨i,rfl⟩,by simp [hb]⟩
    have hALaw : admissible (Matching ed) A := by
      intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact ⟨hV j,(hL (L.get j) (List.get_mem _ _)).2⟩
    have hTotA : total A=total L := by
      rw [show A=List.ofFn (fun j=>(v j,M j)) from rfl,total_ofFn,hTot]
      have HL := total_ofFn (List.get L)
      rw [List.ofFn_get] at HL
      exact HL.symm
    have hMargA (e : E) : listSampleMarginal e A=listSampleMarginal e L := by
      rw [show A=List.ofFn (fun j=>(v j,M j)) from rfl,marginal_ofFn,hMM]
      have HL := marginal_ofFn (List.get L) e
      rw [List.ofFn_get] at HL
      exact HL.symm
    have hQ : ((u i).toNat:ℚ)=(u i:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hi.le
    refine ⟨R,(u i).toNat,?_,by omega,hShort.trans_le hAL.le,
      (fun p hp=>hALaw p (List.mem_filter.mp hp).1),HP.1.trans hTotA,
      fun e=>(HP.2 e).trans (hMargA e),?_⟩
    · change (do
        let x ← samplingExecCircuit cols M
        let p ← samplingOrderedMin (samplingCircuitCandidates w (samplingIntegralCircuit x))
        return ((List.ofFn (fun j=>(w j-p.2*(samplingIntegralCircuit x j:ℚ),M j))).filter
          (fun a=>0<a.1),(samplingIntegralCircuit x p.1).toNat))=some (R,(u i).toNat)
      rw [hD]
      change Option.bind (samplingOrderedMin Candidates) _=_
      rw [H]
      rfl
    · intro D hGrid a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp ha).1
      obtain ⟨z,hz⟩ := hGrid (L.get j) (List.get_mem _ _)
      obtain ⟨Z,hZ⟩ := hGrid (L.get i) (List.get_mem _ _)
      change w j*(D:ℚ)=(z:ℚ) at hz
      change w i*(D:ℚ)=(Z:ℚ) at hZ
      refine ⟨z*u i-Z*u j,?_⟩
      show v j*((D*(u i).toNat:ℕ):ℚ)=_
      rw [Nat.cast_mul,hQ]
      unfold v
      rw [sub_mul,Int.cast_sub,Int.cast_mul,Int.cast_mul,hθ]
      have H₁ : w j*((D:ℚ)*(u i:ℚ))=(z:ℚ)*(u i:ℚ) := by rw [← mul_assoc,hz]
      have H₂ : w i/(u i:ℚ)*(u j:ℚ)*((D:ℚ)*(u i:ℚ))=(Z:ℚ)*(u j:ℚ) := by
        rw [← hZ]
        field_simp [hiQ.ne'] <;> ring
      rw [H₁,H₂]

#print axioms sampling_exec_compress_once_correct
end FKS
