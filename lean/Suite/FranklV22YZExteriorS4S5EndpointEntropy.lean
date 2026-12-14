import Suite.FranklV22YZExteriorS4IStarLikelihoodArm
import Suite.FranklV22YZExteriorS5ActualOrientationIntegrated

namespace FranklV22YZExteriorS5ActualOrientationMix
open Real Finset FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZExteriorS4IStar
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualUniqueOmittingPool (oriented)
open FranklV22YZExteriorActualMarkedSingleReturn (event_disjoint_add)
open scoped BigOperators
open Classical
variable {Ω A : Type*} [Fintype Ω]

theorem entropy_push_bool_event (q : Ω→ℝ) (q1 : ∑ z,q z=1) (f : Ω→Bool) :
    H (push f q)=binEntropy (oneReturnEvent q (fun z=>f z=false)) := by
  have S := (push_total f q).trans q1
  rw [Fintype.sum_bool] at S
  have E : push f q true=1-push f q false := by linarith
  have F : push f q false = oneReturnEvent q (fun z=>f z=false) := by
    simp only [push,oneReturnEvent,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases H : f z=false <;> simp [H]
  rw [←F]
  unfold H FranklV22YZEndpointGibbs.E binEntropy
  rw [Fintype.sum_bool]
  simp only [log_inv, E]
  ring

theorem actual_S4_endpoint_eq_rawPsi {n : ℕ}
    (q : Ω→ℝ) (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1) (ret : Ω→Fin n→A×A)
    (t : Ω→Bool) (om : A→Bool) (b : Fin n)
    (T : ∀ z,0<q z→t z=(!(om (ret z b).1 && om (ret z b).2))) :
    let u := oneReturnEvent q (fun z=>t z=false)
    let w := fun l : Fin 2=>oneReturnEvent q (fun z=>t z=true ∧ om (oriented (ret z b) l)=true)
    let B := fun z=>(!(om (ret z b).1),!(om (ret z b).2))
    let P := push B q
    let C := fun l : Fin 2=> H (push (armUnionOther (decide (l≠0))) P) -
      H (push (armOther (decide (l≠0))) P)
    (∑ l : Fin 2,(min (binEntropy u) (binEntropy (u+w l))-C l))=rawPsi P := by
  dsimp only
  let u := oneReturnEvent q (fun z=>t z=false)
  let w := fun l : Fin 2=>oneReturnEvent q (fun z=>t z=true ∧ om (oriented (ret z b) l)=true)
  let B := fun z=>(!(om (ret z b).1),!(om (ret z b).2))
  let P := push B q
  have TF (z : Ω) (Z : 0<q z) : U (B z)=t z := by
    rw [T z Z]
    unfold U B
    cases om (ret z b).1 <;> cases om (ret z b).2 <;> rfl
  have TU : H (push U P)=binEntropy u := by
    rw [push_comp,entropy_push_bool_event q q1]
    congr 1
    unfold oneReturnEvent u
    apply sum_congr rfl
    intro z _
    rcases eq_or_lt_of_le (q0 z) with Z|Z
    · simp [←Z]
    · simp [TF z Z]
  have BS (l : Fin 2) (z : Ω) : armSelf (decide (l≠0)) (B z)=!(om (oriented (ret z b) l)) := by
    fin_cases l <;> rfl
  have BU (l : Fin 2) : H (push (armSelf (decide (l≠0))) P)=binEntropy (u+w l) := by
    rw [push_comp,entropy_push_bool_event q q1]
    congr 1
    unfold u w
    rw [←event_disjoint_add _ _ _ (fun z A B=>by simp [A] at B)]
    unfold oneReturnEvent
    apply sum_congr rfl
    intro z _
    rcases eq_or_lt_of_le (q0 z) with Z|Z
    · simp [←Z]
    · simp only [Function.comp_apply,BS]
      have R := T z Z
      fin_cases l <;>
        cases I : om (ret z b).1 <;> cases J : om (ret z b).2 <;>
        simp_all [oriented]
  rw [Fin.sum_univ_two,←TU,←BU,←BU]
  unfold rawPsi armSelf armOther armUnionOther
  norm_num
  ring

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_S4_endpoint_eq_rawPsi
