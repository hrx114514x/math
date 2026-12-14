import Suite.FKSSamplingRationalFaceDimension

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Leftmost minimum in the supplied order. None precisely on the
empty list. The selector performs only rational comparisons. -/
def samplingOrderedMin : List (I×ℚ) → Option (I×ℚ)
  | [] => none
  | p::ps =>
    match samplingOrderedMin ps with
    | none => some p
    | some q => some (if p.2≤q.2 then p else q)

theorem sampling_ordered_min_none (L : List (I×ℚ)) : samplingOrderedMin L=none ↔ L=[] := by
  cases L with
  | nil => simp [samplingOrderedMin]
  | cons p L =>
    cases H : samplingOrderedMin L <;> simp [samplingOrderedMin,H]

theorem sampling_ordered_min_sound (L : List (I×ℚ)) (p : I×ℚ)
    (hp : samplingOrderedMin L=some p) :
    p∈L ∧ ∀ q∈L,p.2≤q.2 := by
  induction L generalizing p with
  | nil => simp [samplingOrderedMin] at hp
  | cons a L ih =>
    cases H : samplingOrderedMin L with
    | none =>
      have hL := (sampling_ordered_min_none L).mp H
      subst L
      simp [samplingOrderedMin] at hp
      subst p
      simp
    | some b =>
      have hB := ih b H
      simp only [samplingOrderedMin,H,Option.some.injEq] at hp
      split at hp
      · rename_i hab
        subst p
        refine ⟨List.mem_cons_self,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact le_rfl
        · exact hab.trans (hB.2 q hq)
      · rename_i hba
        subst p
        refine ⟨List.mem_cons_of_mem _ hB.1,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact (lt_of_not_ge hba).le
        · exact hB.2 q hq

def samplingExecRow (A : I→E→ℚ) (x : E→ℚ) (i : I) : ℚ := ∑ e,A i e*x e

theorem sampling_exec_row_eq (A : I→E→ℚ) (x : E→ℚ) (i : I) :
    samplingExecRow A x i=samplingRowValue A x i := rfl

def samplingBoundaryCandidates (order : List I) (A : I→E→ℚ) (b : I→ℚ) (x d : E→ℚ) :
    List (I×ℚ) :=
  order.filterMap fun i =>
    if 0<samplingExecRow A d i then
      some (i,(b i-samplingExecRow A x i)/samplingExecRow A d i)
    else none

def samplingExecBoundary (order : List I) (A : I→E→ℚ) (b : I→ℚ) (x d : E→ℚ) :
    Option (I×ℚ) := samplingOrderedMin (samplingBoundaryCandidates order A b x d)

theorem sampling_boundary_candidate_mem (order : List I) (A : I→E→ℚ) (b : I→ℚ)
    (x d : E→ℚ) (i : I) (u : ℚ) :
    (i,u)∈samplingBoundaryCandidates order A b x d ↔
    i∈order ∧ 0<samplingRowValue A d i ∧
      u=(b i-samplingRowValue A x i)/samplingRowValue A d i := by
  unfold samplingBoundaryCandidates
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j,hj,h⟩
    split at h
    · rename_i hpos
      have H := Option.some.inj h
      have hI := congrArg Prod.fst H
      have hU := congrArg Prod.snd H
      change j=i at hI
      subst j
      exact ⟨hj,hpos,hU.symm⟩
    · contradiction
  · rintro ⟨hi,hd,rfl⟩
    exact ⟨i,hi,by simp [sampling_exec_row_eq,hd]⟩

/-- Executable first boundary, with feasibility and strict rank increase.
The order is supplied as input, and the program never uses a choice axiom. -/
theorem sampling_exec_boundary_correct (order : List I) (hOrder : ∀ i,i∈order)
    (A : I→E→ℚ) (b : I→ℚ) (x d : E→ℚ)
    (hx : ∀ i,samplingRowValue A x i≤b i)
    (hd : ∀ i∈samplingTightRows A b x,samplingRowValue A d i=0)
    (hp : ∃ i,0<samplingRowValue A d i) :
    ∃ (j : I) (u : ℚ),
      samplingExecBoundary order A b x d=some (j,u) ∧ 0<u ∧
      0<samplingRowValue A d j ∧
      u=(b j-samplingRowValue A x j)/samplingRowValue A d j ∧
      (∀ k,samplingRowValue A (fun e=>x e+u*d e) k≤b k) ∧
      samplingTightRows A b x⊆samplingTightRows A b (fun e=>x e+u*d e) ∧
      j∈samplingTightRows A b (fun e=>x e+u*d e) ∧
      samplingTightRowSpan A b x<samplingTightRowSpan A b (fun e=>x e+u*d e) := by
  let L := samplingBoundaryCandidates order A b x d
  have hCand (j : I) (hj : 0<samplingRowValue A d j) :
      (j,(b j-samplingRowValue A x j)/samplingRowValue A d j)∈L :=
    (sampling_boundary_candidate_mem order A b x d _ _).mpr ⟨hOrder j,hj,rfl⟩
  cases Hmin : samplingOrderedMin L with
  | none =>
    obtain ⟨i,hi⟩ := hp
    have HH := hCand i hi
    rw [(sampling_ordered_min_none L).mp Hmin] at HH
    exact False.elim (List.not_mem_nil HH)
  | some p =>
    rcases p with ⟨j,u⟩
    obtain ⟨hMem,hMin⟩ := sampling_ordered_min_sound L (j,u) Hmin
    obtain ⟨_,hDj,hU⟩ := (sampling_boundary_candidate_mem order A b x d j u).mp hMem
    have hNew : j∉samplingTightRows A b x := fun H=>hDj.ne' (hd j H)
    have hSl : samplingRowValue A x j<b j := lt_of_le_of_ne (hx j)
      (fun H=>hNew ((sampling_tight_row_mem A b x j).mpr H))
    have hu : 0<u := hU.symm ▸ div_pos (sub_pos.mpr hSl) hDj
    let z (e : E) := x e+u*d e
    have hZ (i : I) : samplingRowValue A z i≤b i := by
      unfold z
      rw [sampling_row_value_step]
      by_cases hi : 0<samplingRowValue A d i
      · have HH := (le_div_iff₀ hi).mp (hMin _ (hCand i hi))
        linarith only [HH]
      · have HH := mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_gt hi)
        linarith only [HH,hx i]
    have hT : samplingTightRows A b x⊆samplingTightRows A b z := by
      intro i hi
      apply (sampling_tight_row_mem A b z i).mpr
      unfold z
      rw [sampling_row_value_step,hd i hi,mul_zero,add_zero]
      exact (sampling_tight_row_mem A b x i).mp hi
    have hJ : j∈samplingTightRows A b z := by
      apply (sampling_tight_row_mem A b z j).mpr
      unfold z
      rw [sampling_row_value_step,hU,div_mul_cancel₀ _ hDj.ne']
      ring
    exact ⟨j,u,Hmin,hu,hDj,hU,hZ,hT,hJ,sampling_new_row_increases_span A b x z d hT hd hJ hDj⟩

#print axioms sampling_exec_boundary_correct
end FKS
