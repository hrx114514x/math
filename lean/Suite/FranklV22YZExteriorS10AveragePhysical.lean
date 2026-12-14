import Suite.FranklV22YZExteriorS10Average
import Suite.FranklV22YZExteriorS10PhysicalCapture

namespace FranklV22YZExteriorS10Average
open Finset FranklV10MaskedConstants FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorS10TupleLaw FranklV22YZExteriorS10Capture
open FranklV22YZExteriorActualUniqueOmittingPool
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent returnRectangle)
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorActualHistoryMoments
open FranklV22YZExteriorActualMarkedSingleReturn
open FranklV22YZExteriorActualMarkedMoments (om_pair_law_normalized)
open FranklV22YZExteriorLiteralConditionalCategory
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

set_option maxHeartbeats 2000000 in
theorem actual_original_s10_average_captures_marked_increment {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin N) (d : A×A)
    (eps U : ℝ) :
    let om := fun a=> !(X a i)
    let x := fun a=>forecast p pre om (pre a)
    let pp : A×A→ℝ := fun z=>p z.1*p z.2
    let R := finiteReceipt H X
    let hist := fun z : A×A=>(pre z.1,pre z.2)
    let E := fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z
    let mass := coarseMass pp R hist d
    let u := fun h=>coarseAbsent pp R (fun r=>r.2 i) hist d h/mass h
    let v := fun h=>coarseMarked pp R (fun r=>r.2 i) hist d E h/mass h
    (∑ h,if ∀ j,marked eps U (forecast p pre om) (h j) then
      mass h * max 0 (bitEntropy (u h+v h)-bitEntropy (u h)) else 0) ≤
      (∑ b : Fin 3,expectedSlotCharge pp R (fun r=>r.2 i) d hist om b)/3 := by
  classical
  dsimp only
  let om := fun a=> !(X a i)
  let x := fun a=>forecast p pre om (pre a)
  let pp : A×A→ℝ := fun z=>p z.1*p z.2
  let R := finiteReceipt H X
  let hist := fun z : A×A=>(pre z.1,pre z.2)
  let E := fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z
  let mass := coarseMass pp R hist d
  let u := fun h=>coarseAbsent pp R (fun r=>r.2 i) hist d h/mass h
  let v := fun h=>coarseMarked pp R (fun r=>r.2 i) hist d E h/mass h
  let L := tupleLaw pp R d
  let T := fun z : Fin 3→A×A =>(R (z 0)).2 i
  have pp0 (z : A×A) : 0≤pp z := mul_nonneg (p0 z.1) (p0 z.2)
  have pp1 : ∑ z,pp z=1 := om_pair_law_normalized p p1
  have P := tuple_law_probability pp pp0 pp1 R d
  have F := common_law_exact_factor L (tupleHist hist) (fun _=>d) P.1 P.2
  rw [exact_original_s10_average_eq_slot0 pp pp0 pp1 R (fun r=>r.2 i) d hist om]
  unfold expectedSlotCharge
  apply sum_le_sum
  intro h _
  let q := commonLaw L (tupleHist hist) (fun _=>d) h
  have Mass : commonMass L (tupleHist hist) h = mass h := tuple_history_mass pp R d hist h
  have M0 : 0≤mass h := Mass ▸ F.1 h
  change (if ∀ j,marked eps U (forecast p pre om) (h j) then
    mass h * max 0 (bitEntropy (u h+v h)-bitEntropy (u h)) else 0) ≤
      commonMass L (tupleHist hist) h * slotCharge q T om 0
  rw [Mass]
  rcases eq_or_lt_of_le M0 with Q|Q
  · simp [←Q]
  · have MQ : 0<commonMass L (tupleHist hist) h := Mass.symm ▸ Q
    have Guard (z : Fin 3→A×A) (S : 0<q z) (Pr : T z=true) (j : Fin 3) :
        ¬(om (z j).1=true ∧ om (z j).2=true) := by
      have B := (positive_common_support L P.1 P.2 (tupleHist hist) (fun _=>d) MQ z).mp S
      obtain ⟨r,G⟩ := tuple_positive_common_receipt pp pp0 pp1 R d B.2
      have G' : (R (z j)).2 i=true := by rw [G j,←G 0]; exact Pr
      change (X (z j).1 i || X (z j).2 i)=true at G'
      cases D : X (z j).1 i <;> cases V : X (z j).2 i <;> simp_all [om]
    let ua := oneReturnEvent q (fun z=>T z=false)
    let wa := fun l=>oneReturnEvent q (fun z=>T z=true ∧ om (oriented (z 0) l)=true)
    let va := fun l=>∑ s : Fin 3→Fin 2,oneReturnEvent q (fun z=>T z=true ∧ s 0=l ∧ poolOmitted om z s)
    let charge := fun l=>bitEntropy (ua+va l)-min (bitEntropy ua) (bitEntropy (ua+wa l))
    have C0 (l : Fin 2) : 0≤charge l :=
      (le_max_left _ _).trans (actual_s10_local_stock_capture q (F.2.2.1 h) (F.2.2.2.1 h) T om l Guard)
    by_cases K : ∀ j,marked eps U (forecast p pre om) (h j)
    · rw [if_pos K]
      apply mul_le_mul_of_nonneg_left _ Q.le
      let l := selectedHighSide eps U (forecast p pre om) (h 0)
      have Capture := actual_physical_s10_capture p p0 p1 pre H X i d eps U h K Q
      dsimp only at Capture
      have UU := tuple_conditioned_rect_event pp pp0 pp1 R d hist h (fun r=>r.2 i) false (fun _ _=>True)
      dsimp only at UU
      have Ueq : u h=ua := by
        symm
        apply (eq_div_iff Q.ne').2
        rw [mul_comm,←Mass]
        have U' : commonMass L (tupleHist hist) h * oneReturnEvent q (fun z=>T z=false) =
            ∑ r,if r.2 i=false then commonMass pp R r*
              returnRectangle (commonLaw pp R d r) (fun j z=>hist z=h j) else 0 := by
          simpa only [and_true,forall_const] using UU
        change _ = coarseAbsent pp R (fun r=>r.2 i) hist d h
        rw [U']
        unfold coarseAbsent
        apply sum_congr rfl
        intro r _
        cases V : r.2 i <;> simp [V]
      have Pay : max 0 (bitEntropy (u h+v h)-bitEntropy (u h))≤charge l := by
        change _≤bitEntropy (ua+va l)-min (bitEntropy ua) (bitEntropy (ua+wa l))
        rw [←Ueq]
        exact Capture.2
      exact Pay.trans (single_le_sum (fun l _=>C0 l) (mem_univ l))
    · rw [if_neg K]
      exact mul_nonneg Q.le (sum_nonneg (fun l _=>C0 l))

end FranklV22YZExteriorS10Average
#print axioms FranklV22YZExteriorS10Average.actual_original_s10_average_captures_marked_increment

