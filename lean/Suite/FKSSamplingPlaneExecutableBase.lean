import Suite.FKSSamplingPlacePartial
import Suite.FKSSamplingListEvents
import Suite.FKSSamplingPlaneSampleEvents

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

instance samplingPlaneLineAvailable_decidable (ed : E→Finset V) (m : Finset E) :
    DecidablePred (planeLineAvailable ed m) := by
  intro j
  unfold planeLineAvailable
  infer_instance

def samplingPlaneAvailable (ed : E→Finset V) (S m : Finset E) : Finset E :=
  S.filter (planeLineAvailable ed m)

theorem sampling_plane_available_eq (ed : E→Finset V) (S m : Finset E) :
    samplingPlaneAvailable ed S m=planeAvail ed S m := by
  classical
  ext e
  simp only [samplingPlaneAvailable,planeAvail,Finset.mem_filter]

def samplingPlaneFreePart (ed : E→Finset V) (S : Finset E) (L : List (SamplingAtom E)) :=
  L.filter (fun a=>samplingPlaneAvailable ed S a.2=S)

def samplingPlaneNotFreePart (ed : E→Finset V) (S : Finset E) (L : List (SamplingAtom E)) :=
  L.filter (fun a=>samplingPlaneAvailable ed S a.2≠S)

def samplingPlanePickPart (ed : E→Finset V) (S m : Finset E) : Option E :=
  if h : (samplingPlaneAvailable ed S m).Nonempty then some ((samplingPlaneAvailable ed S m).min' h) else none

theorem sampling_plane_pick_available (ed : E→Finset V) (S m : Finset E) (e : E)
    (h : samplingPlanePickPart ed S m=some e) : e∈S ∧ planeLineAvailable ed m e := by
  unfold samplingPlanePickPart at h
  split at h
  · obtain rfl := Option.some.inj h
    exact Finset.mem_filter.mp (Finset.min'_mem _ _)
  · contradiction

def samplingPlaneFullyBlocked (ed : E→Finset V) (S m : Finset E) : Prop :=
  ¬(samplingPlaneAvailable ed S m).Nonempty

def samplingPlanePartBlocked (ed : E→Finset V) (S m : Finset E) : Prop :=
  samplingPlaneAvailable ed S m≠S ∧ (samplingPlaneAvailable ed S m).Nonempty

instance samplingPlaneFullyBlocked_decidable (ed : E→Finset V) (S : Finset E) :
    DecidablePred (samplingPlaneFullyBlocked ed S) := by intro m; unfold samplingPlaneFullyBlocked; infer_instance

instance samplingPlanePartBlocked_decidable (ed : E→Finset V) (S : Finset E) :
    DecidablePred (samplingPlanePartBlocked ed S) := by intro m; unfold samplingPlanePartBlocked; infer_instance

def samplingPlaneFullMass (ed : E→Finset V) (S : Finset E) (L : List (SamplingAtom E)) :=
  total (L.filter (fun a=>samplingPlaneFullyBlocked ed S a.2))

def samplingPlanePartialMass (ed : E→Finset V) (S : Finset E) (L : List (SamplingAtom E)) :=
  total (L.filter (fun a=>samplingPlanePartBlocked ed S a.2))

def samplingPlaneBase (ed : E→Finset V) (S : Finset E) (L : List (SamplingAtom E)) :=
  (samplingPlaneNotFreePart ed S L).map (placePartial (samplingPlanePickPart ed S))

def samplingPlaneRationalRestore (ed : E→Finset V) (S : Finset E) (L : List (SamplingAtom E)) (y : E→ℚ) :=
  fillPlaneRemainder S y (samplingPlaneBase ed S L) (samplingPlaneFreePart ed S L)

theorem sampling_plane_partial_chosen_mass (ed : E→Finset V) (S : Finset E) (L : List (SamplingAtom E)) :
    partialChosenMass (samplingPlanePickPart ed S) (samplingPlaneNotFreePart ed S L)=
      samplingPlanePartialMass ed S L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change _=_
    by_cases ha : samplingPlaneAvailable ed S a.2=S
    · simpa [samplingPlaneNotFreePart,samplingPlanePartialMass,samplingPlanePartBlocked,ha] using ih
    · by_cases hn : (samplingPlaneAvailable ed S a.2).Nonempty
      · simpa [samplingPlaneNotFreePart,samplingPlanePartialMass,samplingPlanePartBlocked,samplingPlanePickPart,
          ha,hn,total,partialChosenMass] using congrArg (a.1+·) ih
      · simpa [samplingPlaneNotFreePart,samplingPlanePartialMass,samplingPlanePartBlocked,samplingPlanePickPart,
          ha,hn,total,partialChosenMass] using ih

theorem sampling_plane_three_mass_partition (ed : E→Finset V) (S : Finset E)
    (hS : S.Nonempty) (L : List (SamplingAtom E)) :
    samplingPlaneFullMass ed S L+samplingPlanePartialMass ed S L+total (samplingPlaneFreePart ed S L)=total L := by
  induction L with
  | nil => simp [samplingPlaneFullMass,samplingPlanePartialMass,samplingPlaneFreePart,total]
  | cons a L ih =>
    by_cases ha : samplingPlaneAvailable ed S a.2=S
    · have hn : (samplingPlaneAvailable ed S a.2).Nonempty := ha.symm ▸ hS
      simp [samplingPlaneFullMass,samplingPlanePartialMass,samplingPlaneFreePart,samplingPlanePartBlocked,
        samplingPlaneFullyBlocked,ha,hn,hS.ne_empty,total] at ih ⊢
      linarith only [ih]
    · by_cases hn : (samplingPlaneAvailable ed S a.2).Nonempty
      · simp [samplingPlaneFullMass,samplingPlanePartialMass,samplingPlaneFreePart,samplingPlanePartBlocked,
          samplingPlaneFullyBlocked,ha,hn,hn.ne_empty,total] at ih ⊢
        linarith only [ih]
      · have he : samplingPlaneAvailable ed S a.2=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        simp [samplingPlaneFullMass,samplingPlanePartialMass,samplingPlaneFreePart,samplingPlanePartBlocked,
          samplingPlaneFullyBlocked,ha,hn,he,hS.ne_empty,Ne.symm hS.ne_empty,total] at ih ⊢
        linarith only [ih]
end

#print axioms sampling_plane_partial_chosen_mass
#print axioms sampling_plane_three_mass_partition
end FKS
