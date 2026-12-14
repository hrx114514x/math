import Suite.FranklV22YZExteriorS5OriginalEntropyCurvature
import Suite.FranklV22YZExteriorActualUniqueOmittingPool
import Suite.FranklV22YZExteriorActualMarkedReceiptTower

namespace FranklV22YZExteriorS5ActualGroupedPoolCurvature
open Real Finset Set
open FranklV22YZExteriorActualUniqueOmittingPool
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedSingleReturn (event_disjoint_add)
open FranklV22YZExteriorS5OriginalEntropyCurvature
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

def poolOmit {k : ℕ} (om : A→Bool) (z : Fin k→A×A) (o : Fin k→Fin 2) : Prop :=
  ∀ i,om (oriented (z i) (o i))=true

omit [Fintype A] in
theorem true_union_and_pool_imply_splits {k : ℕ} (om : A→Bool) (z : Fin k→A×A)
    (P : ∀ j,¬(om (z j).1=true ∧ om (z j).2=true)) (s : Fin k→Fin 2) (O : poolOmit om z s) :
    ∀ j,om (z j).1≠om (z j).2 := by
  intro j
  by_cases S : s j=0
  · have T : om (z j).1=true := by simpa [oriented,S] using O j
    intro E
    exact P j ⟨T,E.symm.trans T⟩
  · have T : om (z j).2=true := by simpa [oriented,S] using O j
    intro E
    exact P j ⟨E.trans T,T⟩

noncomputable def groupedInc {k : ℕ} (q : (Fin k→A×A)→ℝ) (t : (Fin k→A×A)→Bool)
    (om : A→Bool) (b : Fin k) (l : Fin 2) (o : Fin k→Fin 2) :=
  if o b=l then oneReturnEvent q (fun z=>t z=true ∧ poolOmit om z o) else 0

/-- At true union presence there is at most one omitted pool. Thus the
grouped increment is just a genuine disjoint event and fits the physical
one-arm increment w_l even at boundary-rate cells. -/
theorem actual_groupedInc_sum_eq_event {k : ℕ} (q : (Fin k→A×A)→ℝ) (q0 : ∀ z,0≤q z)
    (t : (Fin k→A×A)→Bool) (om : A→Bool) (b : Fin k) (l : Fin 2)
    (P : ∀ z,0<q z→t z=true→∀ j,¬(om (z j).1=true ∧ om (z j).2=true)) :
    (∑ o,groupedInc q t om b l o)=
      oneReturnEvent q (fun z=>t z=true ∧ ∃ o, o b=l ∧ poolOmit om z o) := by
  classical
  unfold groupedInc
  have E (o : Fin k→Fin 2) :
      (if o b=l then oneReturnEvent q (fun z=> t z=true ∧ poolOmit om z o) else 0) =
      ∑ z,if t z=true ∧ o b=l ∧ poolOmit om z o then q z else 0 := by
    by_cases H : o b=l
    · simp only [H,if_true,oneReturnEvent]
      apply sum_congr rfl
      intro z _
      by_cases G : t z=true ∧ poolOmit om z o <;> simp [G]
    · simp [H,oneReturnEvent]
  calc
    _ = ∑ o : Fin k→Fin 2, ∑ z, if t z=true ∧ o b=l ∧ poolOmit om z o then q z else 0 :=
      sum_congr rfl (fun o _=>E o)
    _ = _ := by
      unfold oneReturnEvent
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rcases eq_or_lt_of_le (q0 z) with Z | Z
      · simp [←Z]
      · by_cases T : t z=true
        · by_cases Q : ∃ s,poolOmit om z s
          · obtain ⟨s,S⟩ := Q
            obtain ⟨a,A,B⟩ := literal_single_omitting_pool om z
                (true_union_and_pool_imply_splits om z (P z Z T) s S)
            have F : (∃ o,o b=l∧poolOmit om z o) ↔ a b=l := by
              constructor
              · rintro ⟨o,J,K⟩
                rw [B o K] at J
                exact J
              · exact fun K=>⟨a,K,A⟩
            rw [sum_eq_single a]
            · by_cases J : a b=l <;> simp [T,J,F,show poolOmit om z a from A]
            · intro o _ H
              have E : ¬poolOmit om z o := fun G=>H (B o G)
              simp [E]
            · simp
          · push_neg at Q
            have W : ¬∃ o,o b=l∧poolOmit om z o := fun ⟨o,_,O⟩=>Q o O
            simp [Q,W]
        · simp [T]

theorem actual_S5_grouped_pool_retains_curvature
    {k : ℕ} (q : (Fin k→A×A)→ℝ) (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1)
    (t : (Fin k→A×A)→Bool) (om : A→Bool) (b : Fin k) (l : Fin 2)
    (P : ∀ z,0<q z→t z=true→∀ j,¬(om (z j).1=true ∧ om (z j).2=true)) :
    let u := oneReturnEvent q (fun z=>t z=false)
    let inc := groupedInc q t om b l
    let v := ∑ o,inc o
    binEntropy (u+v)-binEntropy u +
      (1/(2*entropyWeight u))*(v^2-∑ o,(inc o)^2) ≤
      ∑ o,(binEntropy (u+inc o)-binEntropy u) := by
  classical
  dsimp only
  let u := oneReturnEvent q (fun z=>t z=false)
  let inc := groupedInc q t om b l
  let v := ∑ o,inc o
  have U0 : 0≤u := event_nonneg q q0 _
  have U1 : u≤1 := event_le_one q q0 q1 _
  have V0 (o : Fin k→Fin 2) : 0 ≤ inc o := by
    unfold inc groupedInc
    split
    · exact event_nonneg q q0 _
    · exact le_rfl
  have B : u+v≤1 := by
    unfold u v inc
    rw [actual_groupedInc_sum_eq_event q q0 t om b l P]
    have H := event_disjoint_add q (fun z=>t z=false)
      (fun z=>t z=true ∧ ∃ o,o b=l ∧ poolOmit om z o) (fun z A B=>by simp [A] at B)
    rw [←H]
    exact event_le_one q q0 q1 _
  rcases lt_or_eq_of_le U1 with L|E
  · exact original_S5_grouped_entropy_lower ⟨U0,L⟩ inc V0 B
  · have T : v=0 := le_antisymm (by linarith only [B,E]) (sum_nonneg fun o _=>V0 o)
    have F (o : Fin k→Fin 2) : inc o=0 := by
      have W : inc o≤v := single_le_sum (fun j _=>V0 j) (mem_univ o)
      exact le_antisymm (W.trans_eq T) (V0 o)
    change binEntropy (u+v)-binEntropy u +(1/(2*entropyWeight u))*(v^2-∑ o,(inc o)^2) ≤
      ∑ o,(binEntropy (u+inc o)-binEntropy u)
    simp [T,F]

end FranklV22YZExteriorS5ActualGroupedPoolCurvature
#print axioms FranklV22YZExteriorS5ActualGroupedPoolCurvature.actual_S5_grouped_pool_retains_curvature
