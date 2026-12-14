import Suite.FranklV22YZExteriorS10TupleLaw
import Suite.FranklV22YZExteriorS10StockCapture
import Suite.FranklV22YZExteriorActualReturnExchangeability

namespace FranklV22YZExteriorS10Average
open Finset FranklV10MaskedConstants FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualReturnExchangeability (permTuple)
open FranklV22YZExteriorS10TupleLaw FranklV22YZExteriorS10Capture
open FranklV22YZExteriorActualUniqueOmittingPool (oriented)
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open scoped BigOperators
open Classical
variable {A R P : Type*} [Fintype A] [Fintype R] [Fintype P]
local notation "Z" => (Fin 3→A×A)

omit [Fintype P] in
theorem marginal_perm (p : A×A→ℝ) (receipt : A×A→R) (d : A×A)
    (π : Equiv.Perm (Fin 3)) (z : Z) :
    tupleLaw p receipt d (permTuple π z)=tupleLaw p receipt d z := by
  unfold tupleLaw
  apply sum_congr rfl
  intro r _
  change commonMass p receipt r * (∏ j,commonLaw p receipt d r (z (π j)))=_
  rw [Equiv.prod_comp π (fun j=>commonLaw p receipt d r (z j))]

theorem marginal_history_perm (p : A×A→ℝ) (receipt : A×A→R) (d : A×A)
    (hist : A×A→P) (π : Equiv.Perm (Fin 3)) (h : Fin 3→P) :
    commonMass (tupleLaw p receipt d) (tupleHist hist) (permTuple π h)=
      commonMass (tupleLaw p receipt d) (tupleHist hist) h := by
  classical
  unfold commonMass
  rw [←Equiv.sum_comp (permTuple π)]
  apply sum_congr rfl
  intro z _
  unfold commonJoint
  have J : tupleHist hist (permTuple π z)=permTuple π (tupleHist hist z) := rfl
  rw [J,marginal_perm p receipt d π]
  simp only [Equiv.apply_eq_iff_eq]
  by_cases H : tupleHist hist z=h <;> simp [H]

theorem marginal_posterior_event_perm (p : A×A→ℝ) (receipt : A×A→R) (d : A×A)
    (hist : A×A→P) (π : Equiv.Perm (Fin 3)) (h : Fin 3→P)
    (M : 0<commonMass (tupleLaw p receipt d) (tupleHist hist) h)
    (E F : Z→Prop) (EF : ∀ z,E (permTuple π z) ↔ F z) :
    oneReturnEvent (commonLaw (tupleLaw p receipt d) (tupleHist hist) (fun _=>d)
      (permTuple π h)) E =
    oneReturnEvent (commonLaw (tupleLaw p receipt d) (tupleHist hist) (fun _=>d) h) F := by
  classical
  unfold oneReturnEvent
  rw [←Equiv.sum_comp (permTuple π)]
  apply sum_congr rfl
  intro z _
  have J : tupleHist hist (permTuple π z)=permTuple π (tupleHist hist z) := rfl
  unfold commonLaw
  rw [marginal_history_perm p receipt d hist π h,if_neg M.ne',if_neg M.ne']
  unfold commonJoint
  simp only [EF,J,marginal_perm p receipt d π,Equiv.apply_eq_iff_eq]
  by_cases G : F z <;> by_cases H : tupleHist hist z=h <;> simp [G,H]

omit [Fintype A] [Fintype P] [Fintype R] in
theorem pool_omitted_perm (om : A→Bool) (π : Equiv.Perm (Fin 3)) (z : Z) (s : Fin 3→Fin 2) :
    poolOmitted om (permTuple π z) (permTuple π s) ↔ poolOmitted om z s := by
  constructor
  · intro W j
    simpa [permTuple] using W (π.symm j)
  · intro W j
    exact W (π j)

omit [Fintype P] [Fintype R] in
noncomputable def slotCharge (q : Z→ℝ) (T : Z→Bool) (om : A→Bool) (b : Fin 3) : ℝ :=
  let u := oneReturnEvent q (fun z=>T z=false)
  ∑ l : Fin 2,
    let w := oneReturnEvent q (fun z=>T z=true ∧ om (oriented (z b) l)=true)
    let v := ∑ s : Fin 3→Fin 2,oneReturnEvent q (fun z=>T z=true ∧ s b=l ∧ poolOmitted om z s)
    bitEntropy (u+v)-min (bitEntropy u) (bitEntropy (u+w))

noncomputable def physicalSlotCharge (p : A×A→ℝ) (receipt : A×A→R) (gate : R→Bool) (d : A×A)
    (hist : A×A→P) (om : A→Bool) (b : Fin 3) (h : Fin 3→P) : ℝ :=
  slotCharge (commonLaw (tupleLaw p receipt d) (tupleHist hist) (fun _=>d) h)
    (fun z=>gate (receipt (z b))) om b

theorem physical_slot_charge_perm (p : A×A→ℝ) (receipt : A×A→R) (gate : R→Bool) (d : A×A)
    (hist : A×A→P) (om : A→Bool) (b : Fin 3) (π : Equiv.Perm (Fin 3)) (h : Fin 3→P)
    (M : 0<commonMass (tupleLaw p receipt d) (tupleHist hist) h) :
    physicalSlotCharge p receipt gate d hist om b (permTuple π h)=
      physicalSlotCharge p receipt gate d hist om (π b) h := by
  unfold physicalSlotCharge slotCharge
  dsimp only
  apply sum_congr rfl
  intro l _
  have U := marginal_posterior_event_perm p receipt d hist π h M
    (fun z=>gate (receipt (z b))=false) (fun z=>gate (receipt (z (π b)))=false) (fun _=>Iff.rfl)
  have W := marginal_posterior_event_perm p receipt d hist π h M
    (fun z=>gate (receipt (z b))=true ∧ om (oriented (z b) l)=true)
    (fun z=>gate (receipt (z (π b)))=true ∧ om (oriented (z (π b)) l)=true) (fun _=>Iff.rfl)
  rw [U,W]
  have V :
      (∑ s : Fin 3→Fin 2,oneReturnEvent (commonLaw (tupleLaw p receipt d) (tupleHist hist)
        (fun _=>d) (permTuple π h)) (fun z=>gate (receipt (z b))=true ∧ s b=l ∧ poolOmitted om z s)) =
      ∑ s : Fin 3→Fin 2,oneReturnEvent (commonLaw (tupleLaw p receipt d) (tupleHist hist)
        (fun _=>d) h) (fun z=>gate (receipt (z (π b)))=true ∧ s (π b)=l ∧ poolOmitted om z s) := by
    rw [←Equiv.sum_comp (permTuple π)]
    apply sum_congr rfl
    intro s _
    apply marginal_posterior_event_perm p receipt d hist π h M
    intro z
    change (gate (receipt (z (π b)))=true ∧ s (π b)=l ∧
      poolOmitted om (permTuple π z) (permTuple π s)) ↔ _
    rw [pool_omitted_perm]
  rw [V]

noncomputable def expectedSlotCharge (p : A×A→ℝ) (receipt : A×A→R) (gate : R→Bool) (d : A×A)
    (hist : A×A→P) (om : A→Bool) (b : Fin 3) : ℝ :=
  ∑ h,commonMass (tupleLaw p receipt d) (tupleHist hist) h *
    physicalSlotCharge p receipt gate d hist om b h

theorem expected_slot_charge_perm (p : A×A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (receipt : A×A→R) (gate : R→Bool) (d : A×A) (hist : A×A→P) (om : A→Bool)
    (b : Fin 3) (π : Equiv.Perm (Fin 3)) :
    expectedSlotCharge p receipt gate d hist om b =
      expectedSlotCharge p receipt gate d hist om (π b) := by
  unfold expectedSlotCharge
  rw [←Equiv.sum_comp (permTuple π)]
  apply sum_congr rfl
  intro h _
  rw [marginal_history_perm p receipt d hist π]
  have P := tuple_law_probability p p0 p1 receipt d
  have M := (common_law_exact_factor _ (tupleHist hist) (fun _=>d) P.1 P.2).1 h
  rcases eq_or_lt_of_le M with KZ|KZ
  · rw [←KZ,zero_mul,zero_mul]
  · rw [physical_slot_charge_perm p receipt gate d hist om b π h KZ]

theorem exact_original_s10_average_eq_slot0 (p : A×A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (receipt : A×A→R) (gate : R→Bool) (d : A×A) (hist : A×A→P) (om : A→Bool) :
    (∑ b : Fin 3,expectedSlotCharge p receipt gate d hist om b)/3 =
      expectedSlotCharge p receipt gate d hist om 0 := by
  have E (b : Fin 3) : expectedSlotCharge p receipt gate d hist om b =
      expectedSlotCharge p receipt gate d hist om 0 := by
    simpa using (expected_slot_charge_perm p p0 p1 receipt gate d hist om 0 (Equiv.swap 0 b)).symm
  simp_rw [E]
  simp

end FranklV22YZExteriorS10Average
#print axioms FranklV22YZExteriorS10Average.exact_original_s10_average_eq_slot0

