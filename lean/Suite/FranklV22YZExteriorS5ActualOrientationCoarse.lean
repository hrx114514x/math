import Suite.FranklV22YZExteriorS5ActualOrientationPool

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorS5ActualGroupedPoolCurvature
open FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorActualMarkedSingleReturn (event_disjoint_add)
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

theorem actual_joint_gate_history_mass {n : ℕ}
    (p : A×A→ℝ) (receipt : A×A→R) (hist : A×A→J)
    (d : A×A) (gate : R→Bool) (h : Fin n→J) :
    (∑ r,gateHistoryWeight p receipt hist d gate r h) =
      oneReturnEvent (originalReturnedLaw p receipt d)
        (fun z=>gate z.1=true ∧ seenHistory hist z=h) := by
  classical
  let q := commonLaw p receipt d
  have F (r : R) :
      (∏ i,commonMass (q r) hist (h i))=
        returnRectangle (q r) (fun i z=>hist z=h i) := by
    rw [return_rectangle_factor]
    exact prod_congr rfl (fun i _=>rfl)
  calc
    _ = ∑ r,(if gate r then commonMass p receipt r else 0) *
        returnRectangle (q r) (fun i z=>hist z=h i) := by
      apply sum_congr rfl
      intro r _
      unfold gateHistoryWeight
      exact congrArg (fun x=>(if gate r then commonMass p receipt r else 0)*x) (F r)
    _ = _ := ?_
  unfold oneReturnEvent originalReturnedLaw
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  by_cases G : gate r=true
  · simp only [G,if_true,true_and]
    unfold returnRectangle
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    have H : (∀ i,hist (v i)=h i) ↔ seenHistory hist (r,v)=h :=
      ⟨fun E=>funext E,fun E=>congrFun E⟩
    by_cases P : seenHistory hist (r,v)=h
    · rw [if_pos P,if_pos (H.mpr P)]
    · rw [if_neg P,if_neg (fun B=>P (H.mp B)),mul_zero]
  · simp [G]

private theorem posterior_event_times_mass {S Y : Type*} [Fintype S] [Fintype Y]
    (w : S→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1)
    (obs : S→Y) (d0 : S) (h : Y) (P : S→Prop) :
    commonMass w obs h * oneReturnEvent (commonLaw w obs d0 h) P =
      oneReturnEvent w (fun z=>obs z=h ∧ P z) := by
  classical
  have F := (common_law_exact_factor w obs d0 w0 w1).2.2.2.2.1
  unfold oneReturnEvent
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases H : P z <;> simp [H,F,commonJoint]

/-- Exact coarse-cell identifies both orientation mass and the natural
u=1-P(T=1|C). The conditional probabilities are only needed where the
original observed history has positive mass. -/
theorem actual_original_orientation_coarse_weights {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (h : Fin n→J) (σ : Fin n→Fin 2) (d0 : R×(Fin n→A×A)) :
    let w := originalReturnedLaw p receipt d
    let M := ∑ r,gateHistoryWeight p receipt hist d (fun _=>true) r h
    let N := ∑ r,gateHistoryWeight p receipt hist d gate r h
    let q := commonLaw w (seenHistory hist) d0 h
    M=commonMass w (seenHistory hist) h ∧
    N=M*oneReturnEvent q (fun z=>gate z.1=true) ∧
    orientationMass p receipt hist d gate om h σ =
       M*oneReturnEvent q (fun z=>gate z.1=true ∧ poolOmit om z.2 σ) ∧
    (0<M → 1-N/M=oneReturnEvent q (fun z=>gate z.1=false)) := by
  dsimp only
  let w : R×(Fin n→A×A)→ℝ := originalReturnedLaw p receipt d
  let M := ∑ r,gateHistoryWeight p receipt hist d (fun _=>true) r h
  let N := ∑ r,gateHistoryWeight p receipt hist d gate r h
  let q := commonLaw w (seenHistory hist) d0 h
  have Z := originalReturnedLaw_normalized (n:=n) p p0 p1 receipt d
  have F := common_law_exact_factor w (seenHistory hist) d0 Z.1 Z.2
  have E (P : R×(Fin n→A×A)→Prop) :=
    posterior_event_times_mass w Z.1 Z.2 (seenHistory hist) d0 h P
  have AM : M=commonMass w (seenHistory hist) h := by
    unfold M
    rw [actual_joint_gate_history_mass]
    unfold commonMass commonJoint oneReturnEvent
    apply sum_congr rfl
    intro z _
    by_cases G : seenHistory hist z=h <;> simp [G,w]
  have B : N=M*oneReturnEvent q (fun z=>gate z.1=true) := by
    unfold N
    rw [actual_joint_gate_history_mass,AM,E]
    congr 1
    funext z
    apply propext
    tauto
  have C : orientationMass p receipt hist d gate om h σ =
       M*oneReturnEvent q (fun z=>gate z.1=true ∧ poolOmit om z.2 σ) := by
    rw [actual_orientation_is_original_omitting_pool p p0 p1 receipt hist d gate om T h σ,AM,E]
    congr 1
    funext z
    apply propext
    tauto
  refine ⟨AM,B,C,?_⟩
  intro H
  change 0<M at H
  change 1-N/M=oneReturnEvent q (fun z=>gate z.1=false)
  have L := event_disjoint_add q (fun z=>gate z.1=true) (fun z=>gate z.1=false)
    (fun z B C=>Bool.noConfusion (B.symm.trans C))
  have U : (fun z : R×(Fin n→A×A)=>gate z.1=true ∨ gate z.1=false) = (fun _=>True) := by
    funext z
    cases G : gate z.1 <;> simp [G]
  rw [U] at L
  have M1 : oneReturnEvent q (fun _=>True)=1 := by simpa [oneReturnEvent] using F.2.2.2.1 h
  rw [M1] at L
  rw [B,mul_comm M,mul_div_assoc,div_self H.ne',mul_one]
  linarith only [L]

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_original_orientation_coarse_weights
