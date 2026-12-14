import Suite.FranklV22YZExteriorActualHistoryStockMoments
import Suite.FranklV22YZExteriorLiteralConditionalCategory
import Mathlib.Tactic.Convert

namespace FranklV22YZExteriorS10TupleLaw
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualHistoryMoments
open scoped BigOperators
open Classical
variable {S R P : Type*} [Fintype S] [Fintype R] [Fintype P]

noncomputable def tupleLaw (p : S→ℝ) (recpt : S→R) (d : S) (z : Fin 3→S) :=
  ∑ r,commonMass p recpt r*(∏ j,commonLaw p recpt d r (z j))

def tupleHist (pre : S→P) (z : Fin 3→S) : Fin 3→P := fun j=>pre (z j)

theorem tuple_law_probability (p : S→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (recpt : S→R) (d : S) :
    (∀ z,0≤tupleLaw p recpt d z) ∧ ∑ z,tupleLaw p recpt d z=1 := by
  have F := common_law_exact_factor p recpt d p0 p1
  constructor
  · intro z
    exact sum_nonneg (fun r _=>mul_nonneg (F.1 r) (prod_nonneg (fun j _=>F.2.2.1 r (z j))))
  · unfold tupleLaw
    rw [sum_comm]
    simp_rw [←mul_sum]
    have J (r : R) : (∑ z : Fin 3→S,∏ j,commonLaw p recpt d r (z j))=1 := by
      rw [←Fintype.prod_sum (fun (_ : Fin 3) z=>commonLaw p recpt d r z)]
      simp [F.2.2.2.1 r]
    simp_rw [J,mul_one]
    exact F.2.1

theorem tuple_positive_common_receipt (p : S→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (recpt : S→R) (d : S) {z : Fin 3→S} (Z : 0<tupleLaw p recpt d z) :
    ∃ r,∀ j,recpt (z j)=r := by
  have F := common_law_exact_factor p recpt d p0 p1
  have W : ∃ r,0<commonMass p recpt r*(∏ j,commonLaw p recpt d r (z j)) := by
    by_contra! N
    exact (not_lt_of_ge (sum_nonpos (fun r _=>N r))) Z
  obtain ⟨r,H⟩ := W
  have r0 : 0<commonMass p recpt r := by
    rcases eq_or_lt_of_le (F.1 r) with Z|Z
    · rw [←Z,zero_mul] at H
      exact (lt_irrefl _ H).elim
    · exact Z
  refine ⟨r,fun j=>?_⟩
  have Wj : 0<commonLaw p recpt d r (z j) := by
    rcases eq_or_lt_of_le (F.2.2.1 r (z j)) with Z|Z
    · rw [prod_eq_zero (mem_univ j) Z.symm,mul_zero] at H
      exact (lt_irrefl _ H).elim
    · exact Z
  exact ((positive_common_support p p0 p1 recpt d r0 (z j)).mp Wj).1

theorem tuple_history_mass (p : S→ℝ) (recpt : S→R) (d : S)
    (pre : S→P) (h : Fin 3→P) :
    commonMass (tupleLaw p recpt d) (tupleHist pre) h = coarseMass p recpt pre d h := by
  classical
  unfold commonMass
  trans (∑ z : Fin 3→S,if tupleHist pre z=h then tupleLaw p recpt d z else 0)
  · apply sum_congr rfl
    intro z _
    by_cases J : tupleHist pre z=h <;> simp [commonJoint,J]
  unfold tupleLaw coarseMass returnRectangle
  have I (z : Fin 3→S) :
      (if tupleHist pre z=h then ∑ r,commonMass p recpt r*(∏ j,commonLaw p recpt d r (z j)) else 0) =
      ∑ r,commonMass p recpt r * (if ∀ j,pre (z j)=h j then ∏ j,commonLaw p recpt d r (z j) else 0) := by
    have E : tupleHist pre z=h ↔ ∀ j,pre (z j)=h j := by
      exact ⟨fun W j=>congrFun W j,funext⟩
    by_cases J : tupleHist pre z=h
    · simp [J,E.mp J]
    · have N : ¬∀ j,pre (z j)=h j := fun V=>J (E.mpr V)
      simp [J,N]
  trans (∑ z : Fin 3→S, ∑ r,commonMass p recpt r *
    (if ∀ j,pre (z j)=h j then ∏ j,commonLaw p recpt d r (z j) else 0))
  · exact sum_congr rfl (fun z _=>I z)
  rw [sum_comm]
  simp_rw [←mul_sum]

/-- Joint numerator of any of the site's rectangular events and a specified
receipt bit, before normalization by the actual predecessor tuple mass. -/
theorem tuple_conditioned_rect_event (p : S→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (recpt : S→R) (d : S) (pre : S→P) (h : Fin 3→P)
    (gate : R→Bool) (b : Bool) (E : Fin 3→S→Prop) :
    let L := tupleLaw p recpt d
    let q := commonLaw L (tupleHist pre) (fun _=>d) h
    commonMass L (tupleHist pre) h *
      oneReturnEvent q (fun z=>gate (recpt (z 0))=b ∧ ∀ j,E j (z j)) =
      ∑ r,if gate r=b then commonMass p recpt r*
        returnRectangle (commonLaw p recpt d r) (fun j z=>pre z=h j ∧ E j z) else 0 := by
  classical
  dsimp only
  let L := tupleLaw p recpt d
  have P1 := tuple_law_probability p p0 p1 recpt d
  have F := common_law_exact_factor L (tupleHist pre) (fun _=>d) P1.1 P1.2
  have F0 := common_law_exact_factor p recpt d p0 p1
  unfold oneReturnEvent
  rw [mul_sum]
  trans (∑ z : Fin 3→S,if gate (recpt (z 0))=b ∧ (∀ j,E j (z j)) then
    commonJoint L (tupleHist pre) h z else 0)
  · apply sum_congr rfl
    intro z _
    by_cases K : gate (recpt (z 0))=b ∧ (∀ j,E j (z j))
    · simpa only [if_pos K] using F.2.2.2.2.1 h z
    · simp [K]
  unfold commonJoint
  have A (z : Fin 3→S) :
    (if gate (recpt (z 0))=b ∧ (∀ j,E j (z j)) then if tupleHist pre z=h then L z else 0 else 0) =
    ∑ r,if gate r=b then commonMass p recpt r*
      (if ∀ j,pre (z j)=h j ∧ E j (z j) then ∏ j,commonLaw p recpt d r (z j) else 0) else 0 := by
    unfold L tupleLaw
    trans (∑ r,if (gate (recpt (z 0))=b ∧ (∀ j,E j (z j))) ∧ tupleHist pre z=h then
      commonMass p recpt r*(∏ j,commonLaw p recpt d r (z j)) else 0)
    · by_cases G : gate (recpt (z 0))=b ∧ (∀ j,E j (z j)) <;>
      by_cases K : tupleHist pre z=h <;> simp [G,K]
    apply sum_congr rfl
    intro r _
    have I : (tupleHist pre z=h ∧ (∀ j,E j (z j))) ↔ ∀ j,pre (z j)=h j ∧ E j (z j) := by
      exact ⟨fun J j=>⟨congrFun J.1 j,J.2 j⟩,fun J=>⟨funext (fun j=>(J j).1),fun j=>(J j).2⟩⟩
    by_cases R : recpt (z 0)=r
    · rw [R]
      have B : ((gate r=b ∧ (∀ j,E j (z j))) ∧ tupleHist pre z=h) ↔
          (gate r=b ∧ ∀ j,pre (z j)=h j ∧ E j (z j)) := by rw [←I]; tauto
      by_cases G : gate r=b <;> by_cases J : ∀ j,pre (z j)=h j ∧ E j (z j)
      · rw [if_pos (B.mpr ⟨G,J⟩),if_pos G,if_pos J]
      · rw [if_neg (fun W=>J (B.mp W).2),if_pos G,if_neg J,mul_zero]
      · rw [if_neg (fun W=>G (B.mp W).1),if_neg G]
      · rw [if_neg (fun W=>G (B.mp W).1),if_neg G]
    · have Z : commonMass p recpt r*(∏ j,commonLaw p recpt d r (z j))=0 := by
        rcases eq_or_lt_of_le (F0.1 r) with K|K
        · simp [←K]
        · have V : commonLaw p recpt d r (z 0)=0 := by simp [commonLaw,K.ne',commonJoint,R]
          rw [prod_eq_zero (mem_univ 0) V,mul_zero]
      by_cases J : gate (recpt (z 0))=b ∧ (∀ j,E j (z j)) <;>
      by_cases K : tupleHist pre z=h <;> by_cases G : gate r=b <;>
      by_cases W : ∀ j,pre (z j)=h j ∧ E j (z j) <;> simp [J,K,G,W,Z]
  trans (∑ z : Fin 3→S,∑ r,if gate r=b then commonMass p recpt r*
      (if ∀ j,pre (z j)=h j ∧ E j (z j) then ∏ j,commonLaw p recpt d r (z j) else 0) else 0)
  · apply sum_congr rfl
    intro z _
    convert A z
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases G : gate r=b
  · simp only [if_pos G,←mul_sum,returnRectangle]
    congr 1
    apply sum_congr rfl
    intro z _
    by_cases W : ∀ j,pre (z j)=h j ∧ E j (z j) <;> simp [W]
  · simp [G]

end FranklV22YZExteriorS10TupleLaw
#print axioms FranklV22YZExteriorS10TupleLaw.tuple_conditioned_rect_event

