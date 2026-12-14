import Suite.FKSSamplingFillCharge
import Suite.FKSSamplingPlaneExecutableRestore

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4100000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Near-plane restoration's exact rational fill operations and a
conservative incidence-query budget for the actual availability tests
in both partitions and the partial-placement pass. -/
def samplingPlaneRationalRestoreCharged (ed : E→Finset V) (S : Finset E)
    (L : List (SamplingAtom E)) (y : E→ℚ) : SamplingScalarTrace (List (SamplingAtom E)) :=
  samplingFillPlaneRemainderCharged S y (samplingPlaneBase ed S L) (samplingPlaneFreePart ed S L)

theorem sampling_plane_restore_charged_result (ed : E→Finset V) (S : Finset E)
    (L : List (SamplingAtom E)) (y : E→ℚ) :
    (samplingPlaneRationalRestoreCharged ed S L y).value=samplingPlaneRationalRestore ed S L y :=
  sampling_fill_plane_remainder_charged_result _ _ _ _

theorem sampling_plane_restore_charged_budget (ed : E→Finset V) (S : Finset E)
    (L : List (SamplingAtom E)) (y : E→ℚ) :
    (samplingPlaneRationalRestoreCharged ed S L y).ratOps≤S.card*(2*L.length+1) := by
  let base := samplingPlaneBase ed S L
  let free := samplingPlaneFreePart ed S L
  have H := sampling_fill_plane_remainder_charged_budget S y base free
  have hparts := (sampling_list_filter_partition L
    (fun m=>samplingPlaneAvailable ed S m=S)).2
  have Hsize : free.length+base.length=L.length := by
    simpa only [base,free,samplingPlaneBase,samplingPlaneNotFreePart,samplingPlaneFreePart,List.length_map] using hparts
  have HB : base.length+1+2*free.length≤2*L.length+1 := by omega
  change (samplingFillPlaneRemainderCharged S y base free).ratOps≤_
  apply H.trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ HB

/-- The explicit availability subroutine scans only lines in S and
edges of the supplied matching. This charge is on conflict queries
before their evaluation on vertex incidence sets. -/
def samplingPlaneAvailabilityConflictCharge (S m : Finset E) : ℕ := S.card*m.card

theorem sampling_plane_restore_availability_budget (S : Finset E) (L : List (SamplingAtom E)) :
    (L.map (fun a=>4*samplingPlaneAvailabilityConflictCharge S a.2)).sum≤
      4*L.length*S.card*Fintype.card E := by
  have H (L : List (SamplingAtom E)) :
      (L.map (fun a=>4*samplingPlaneAvailabilityConflictCharge S a.2)).sum≤
        L.length*(4*S.card*Fintype.card E) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have hA : 4*samplingPlaneAvailabilityConflictCharge S a.2≤4*S.card*Fintype.card E := by
        unfold samplingPlaneAvailabilityConflictCharge
        calc
          _ = (4*S.card)*a.2.card := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_univ _)
      calc
        _ ≤ (4*S.card*Fintype.card E)+L.length*(4*S.card*Fintype.card E) :=
          Nat.add_le_add hA ih
        _ = _ := by ring
  exact (H L).trans_eq (by ring)

#print axioms sampling_plane_restore_charged_result
#print axioms sampling_plane_restore_charged_budget
#print axioms sampling_plane_restore_availability_budget
end FKS
