import Suite.FranklV22YZExteriorS10TupleLaw
import Suite.FranklV22YZExteriorS10StockCapture

namespace FranklV22YZExteriorS10Capture
open Finset FranklV22YZLateS30LiteralPrefix FranklV10MaskedConstants
open FranklV22YZExteriorS10TupleLaw FranklV22YZExteriorActualHistoryMoments
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorActualMarkedSingleReturn
open FranklV22YZExteriorActualMarkedMoments (om_pair_law_normalized)
open FranklV22YZExteriorActualUniqueOmittingPool
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

/-- S10 at literal physical full predecessor history for all three marked
returns. The probability law comes from normalized independent draws at
the actual finite count/union receipt, not parameters supplied by a caller. -/
theorem actual_physical_s10_capture {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin N) (d : A×A)
    (eps U : ℝ) (h : Fin 3→P×P)
    (Marked : ∀ j,marked eps U (forecast p pre (fun a=> !(X a i))) (h j))
    (H0 : 0 < coarseMass (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X)
      (fun z=>(pre z.1,pre z.2)) d h) :
    let om := fun a=> !(X a i)
    let x := fun a=>forecast p pre om (pre a)
    let pp : A×A→ℝ := fun z=>p z.1*p z.2
    let R := finiteReceipt H X
    let hist := fun z : A×A=>(pre z.1,pre z.2)
    let E := fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z
    let mass := coarseMass pp R hist d h
    let u := coarseAbsent pp R (fun r=>r.2 i) hist d h/mass
    let v := coarseMarked pp R (fun r=>r.2 i) hist d E h/mass
    let q := commonLaw (tupleLaw pp R d) (tupleHist hist) (fun _=>d) h
    let T := fun z : Fin 3→A×A =>(R (z 0)).2 i
    let l := selectedHighSide eps U (forecast p pre om) (h 0)
    let w := oneReturnEvent q (fun z=>T z=true ∧ om (oriented (z 0) l)=true)
    let vL := ∑ s : Fin 3→Fin 2,oneReturnEvent q (fun z=>T z=true ∧ s 0=l ∧ poolOmitted om z s)
    v=vL ∧ max 0 (bitEntropy (u+v)-bitEntropy u) ≤
      bitEntropy (u+vL)-min (bitEntropy u) (bitEntropy (u+w)) := by
  dsimp only
  let om := fun a=> !(X a i)
  let x := fun a=>forecast p pre om (pre a)
  let pp : A×A→ℝ := fun z=>p z.1*p z.2
  let R := finiteReceipt H X
  let hist := fun z : A×A=>(pre z.1,pre z.2)
  let E := fun (j : Fin 3) z=>if j=0 then highSole eps U x om z else markedSplit eps U x om z
  let L := tupleLaw pp R d
  let q := commonLaw L (tupleHist hist) (fun _=>d) h
  let l := selectedHighSide eps U (forecast p pre om) (h 0)
  let T := fun z : Fin 3→A×A =>(R (z 0)).2 i
  have pp0 (z : A×A) : 0≤pp z := mul_nonneg (p0 z.1) (p0 z.2)
  have pp1 : ∑ z,pp z=1 := om_pair_law_normalized p p1
  have P := tuple_law_probability pp pp0 pp1 R d
  have F := common_law_exact_factor L (tupleHist hist) (fun _=>d) P.1 P.2
  have Mass := tuple_history_mass pp R d hist h
  have M0 : 0<commonMass L (tupleHist hist) h := Mass.symm ▸ H0
  have S (z : Fin 3→A×A) (Q : 0<q z) :=
    (positive_common_support L P.1 P.2 (tupleHist hist) (fun _=>d) M0 z).mp Q
  have Guard (z : Fin 3→A×A) (Q : 0<q z) (Pr : T z=true) (j : Fin 3) :
      ¬(om (z j).1=true ∧ om (z j).2=true) := by
    obtain ⟨r,G⟩ := tuple_positive_common_receipt pp pp0 pp1 R d (S z Q).2
    have G' : (R (z j)).2 i=true := by rw [G j,←G 0]; exact Pr
    change (X (z j).1 i || X (z j).2 i)=true at G'
    cases D : X (z j).1 i <;> cases V : X (z j).2 i <;> simp_all [om]
  have Mark (z : Fin 3→A×A) (Q : 0<q z) (j : Fin 3) : marked eps U x (z j) := by
    change marked eps U (forecast p pre om) (tupleHist hist z j)
    rw [(S z Q).1]
    exact Marked j
  have High (z : Fin 3→A×A) (Q : 0<q z) : selectedHighSide eps U x (z 0)=l := by
    change selectedHighSide eps U (forecast p pre om) (tupleHist hist z 0)=l
    rw [(S z Q).1]
  have Capture := actual_s10_marked_local_capture q (F.2.2.1 h) (F.2.2.2.1 h) T om eps U x l Guard Mark High
  dsimp only at Capture
  have UU := tuple_conditioned_rect_event pp pp0 pp1 R d hist h (fun r=>r.2 i) false (fun _ _=>True)
  dsimp only at UU
  have Ueq : coarseAbsent pp R (fun r=>r.2 i) hist d h / coarseMass pp R hist d h =
      oneReturnEvent q (fun z=>T z=false) := by
    symm
    apply (eq_div_iff H0.ne').2
    rw [mul_comm,←Mass]
    have U' : commonMass L (tupleHist hist) h * oneReturnEvent q (fun z=>T z=false) =
        ∑ r,if r.2 i=false then commonMass pp R r*
          returnRectangle (commonLaw pp R d r) (fun j z=>hist z=h j) else 0 := by
      simpa only [and_true,forall_const] using UU
    rw [U']
    unfold coarseAbsent
    apply sum_congr rfl
    intro r _
    cases V : r.2 i <;> simp [V]
  have VV := tuple_conditioned_rect_event pp pp0 pp1 R d hist h (fun r=>r.2 i) true E
  have Veq : coarseMarked pp R (fun r=>r.2 i) hist d E h / coarseMass pp R hist d h =
      oneReturnEvent q (fun z=>T z=true ∧ ∀ j,E j (z j)) := by
    symm
    apply (eq_div_iff H0.ne').2
    rw [mul_comm,←Mass]
    exact VV
  change coarseMarked pp R (fun r=>r.2 i) hist d E h / coarseMass pp R hist d h = _ ∧
    max 0 (bitEntropy (coarseAbsent pp R (fun r=>r.2 i) hist d h/coarseMass pp R hist d h+
        coarseMarked pp R (fun r=>r.2 i) hist d E h/coarseMass pp R hist d h)-
      bitEntropy (coarseAbsent pp R (fun r=>r.2 i) hist d h/coarseMass pp R hist d h)) ≤ _
  -- Remaining right-side u is the same literal conditional absence.
  rw [Ueq,Veq]
  convert Capture using 1 <;> simp [Ueq]

end FranklV22YZExteriorS10Capture
#print axioms FranklV22YZExteriorS10Capture.actual_physical_s10_capture

