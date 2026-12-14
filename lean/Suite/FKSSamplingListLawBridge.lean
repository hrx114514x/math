import Suite.SamplingMixtureLaw
import Suite.FKSSamplingEnumerationBudget

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

abbrev SamplingAtom := LeanSuite.SamplingThinning.Atom
abbrev samplingListMass := @LeanSuite.SamplingThinning.total

def finiteSamplingListWeight (m : Finset E) : List (SamplingAtom E) → ℚ
  | [] => 0
  | a :: L => (if a.2=m then a.1 else 0)+finiteSamplingListWeight m L

theorem sampling_list_weight_total (L : List (SamplingAtom E)) :
    (∑ m,finiteSamplingListWeight m L)=samplingListMass L := by
  classical
  induction L with
  | nil => simp [finiteSamplingListWeight,samplingListMass,LeanSuite.SamplingThinning.total]
  | cons a L ih =>
    simp only [finiteSamplingListWeight,Finset.sum_add_distrib,ih,samplingListMass,LeanSuite.SamplingThinning.total]
    rw [Finset.sum_congr rfl (fun m _=>show (if a.2=m then a.1 else 0) =
      (if m=a.2 then a.1 else 0) by
        by_cases H : a.2=m
        · simp only [if_pos H,if_pos H.symm]
        · simp only [if_neg H,if_neg (Ne.symm H)])]
    simp

theorem sampling_list_weight_marginal (L : List (SamplingAtom E)) (e : E) :
    (∑ m,if e∈m then finiteSamplingListWeight m L else 0)=LeanSuite.SamplingThinning.marginal e L := by
  classical
  induction L with
  | nil => simp [finiteSamplingListWeight,LeanSuite.SamplingThinning.marginal]
  | cons a L ih =>
    simp only [LeanSuite.SamplingThinning.marginal,finiteSamplingListWeight]
    have HC : ∀ m : Finset E,
      (if e∈m then (if a.2=m then a.1 else 0)+finiteSamplingListWeight m L else 0)=
      (if m=a.2 then (if e∈a.2 then a.1 else 0) else 0)+(if e∈m then finiteSamplingListWeight m L else 0) := by
      intro m
      by_cases HM : m=a.2
      · subst m
        by_cases HE : e∈a.2 <;> simp [HE]
      · simp [HM,Ne.symm HM]
    simp only [HC,Finset.sum_add_distrib,ih,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem sampling_list_weight_nonnegative (ed : E→Finset V) (L : List (SamplingAtom E))
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L) (m : Finset E) :
    0≤finiteSamplingListWeight m L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    exact add_nonneg (ite_nonneg ((hL a List.mem_cons_self).1) le_rfl)
      (ih (fun b hb=>hL b (List.mem_cons_of_mem a hb)))

theorem sampling_list_positive_weight_matching (ed : E→Finset V) (L : List (SamplingAtom E))
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L) (m : Finset E)
    (h : 0<finiteSamplingListWeight m L) : Matching ed m := by
  induction L with
  | nil => exact (lt_irrefl 0 h).elim
  | cons a L ih =>
    by_cases HM : a.2=m
    · exact HM ▸ (hL a List.mem_cons_self).2
    · exact ih (fun b hb=>hL b (List.mem_cons_of_mem a hb))
        (by simpa only [finiteSamplingListWeight,if_neg HM,zero_add] using h)

def actualSamplingListLaw (L : List (SamplingAtom E)) (m : Finset E) : ℝ :=
  finiteSamplingListWeight m L

theorem actual_sampling_list_is_law (ed : E→Finset V) (L : List (SamplingAtom E))
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L)
    (h1 : samplingListMass L=1) : Law ed (actualSamplingListLaw L) := by
  refine ⟨?_,?_,?_⟩
  · intro m
    change 0≤(finiteSamplingListWeight m L:ℝ)
    exact_mod_cast sampling_list_weight_nonnegative ed L hL m
  · unfold actualSamplingListLaw
    exact_mod_cast (sampling_list_weight_total L).trans h1
  · intro m H
    change 0<(finiteSamplingListWeight m L:ℝ) at H
    exact sampling_list_positive_weight_matching ed L hL m (by exact_mod_cast H)

theorem actual_sampling_list_law_marginal (L : List (SamplingAtom E)) (e : E) :
    marginal (actualSamplingListLaw L) e =
      (LeanSuite.SamplingThinning.marginal e L:ℝ) := by
  classical
  unfold marginal actualSamplingListLaw
  have H := congrArg (fun q : ℚ => (q:ℝ)) (sampling_list_weight_marginal L e)
  push_cast at H
  apply Eq.trans _ H
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : e∈m <;> simp [hm]

theorem sampling_matching_erase (ed : E→Finset V) (e : E) (A : Finset E) (hA : Matching ed A) :
    Matching ed (A.erase e) :=
  fun f hf g hg hne=>hA f (Finset.mem_erase.mp hf).2 g (Finset.mem_erase.mp hg).2 hne

theorem actual_sampling_list_marginal_between_zero_one (ed : E→Finset V) (L : List (SamplingAtom E))
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L)
    (h1 : samplingListMass L=1) (e : E) : let a := LeanSuite.SamplingThinning.marginal e L
    0≤a ∧ a≤1 := by
  let z := fun m=>finiteSamplingListWeight m L
  have hz := sampling_list_weight_nonnegative ed L hL
  have hT := (sampling_list_weight_total L).trans h1
  have hM := sampling_list_weight_marginal L e
  dsimp only
  rw [← hM,← hT]
  exact ⟨Finset.sum_nonneg (by intro m _; split <;> simp [hz]),
    Finset.sum_le_sum (by intro m _; split <;> simp [hz])⟩

#print axioms actual_sampling_list_is_law
#print axioms actual_sampling_list_law_marginal
end FKS
