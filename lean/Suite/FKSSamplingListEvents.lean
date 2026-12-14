import Suite.FKSSamplingListLawBridge
import Suite.FKSSamplingFillFree

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
section
variable {E : Type} [DecidableEq E] [Fintype E]

theorem sampling_list_event_rational_exact (L : List (SamplingAtom E))
    (P : Finset E→Prop) [DecidablePred P] :
    total (L.filter (fun m=>P m.2)) = ∑ m,if P m then finiteSamplingListWeight m L else 0 := by
  classical
  induction L with
  | nil => simp [total,finiteSamplingListWeight]
  | cons p L ih =>
    have H (m : Finset E) :
        (if P m then finiteSamplingListWeight m (p::L) else 0)=
        (if m=p.2 ∧ P p.2 then p.1 else 0)+(if P m then finiteSamplingListWeight m L else 0) := by
      by_cases h : m=p.2
      · subst m
        by_cases hP : P p.2 <;> simp [hP,finiteSamplingListWeight]
      · have hp : p.2≠m := Ne.symm h
        by_cases hP : P m <;> simp [hP,h,hp,finiteSamplingListWeight]
    simp only [H,Finset.sum_add_distrib,← ih]
    have hSingle : (∑ m,if m=p.2 ∧ P p.2 then p.1 else 0)=(if P p.2 then p.1 else 0) := by
      by_cases Hp : P p.2 <;> simp [Hp]
    rw [hSingle]
    by_cases hp : P p.2 <;> simp [hp,total]

theorem sampling_list_event_real_exact (L : List (SamplingAtom E))
    (P : Finset E→Prop) [DecidablePred P] :
    (total (L.filter (fun m=>P m.2)):ℝ) = ∑ m, if P m then actualSamplingListLaw L m else 0 := by
  rw [sampling_list_event_rational_exact L P]
  push_cast
  apply Finset.sum_congr rfl
  intro m _
  by_cases H : P m <;> simp [H,actualSamplingListLaw]

theorem sampling_list_partition_totals (L : List (SamplingAtom E))
    (P : Finset E→Prop) [DecidablePred P] :
    total (L.filter (fun m=>P m.2))+total (L.filter (fun m=>¬P m.2))=total L := by
  classical
  have H : (∑ m,finiteSamplingListWeight m L)=total L := sampling_list_weight_total L
  rw [sampling_list_event_rational_exact L P,sampling_list_event_rational_exact L (fun m=>¬P m),
    ← H,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases H : P m <;> simp [H]
end

#print axioms sampling_list_event_real_exact
end FKS
