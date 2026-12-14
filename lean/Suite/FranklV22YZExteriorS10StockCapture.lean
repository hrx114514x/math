import Suite.FranklV22YZExteriorS10Capture
import Suite.FranklV22YZExteriorActualMarkedReceiptTower
import Suite.FranklV10MaskedBase

namespace FranklV22YZExteriorS10Capture
open Finset Set FranklV10MaskedConstants FranklV10MaskedBase
open FranklV22YZExteriorActualUniqueOmittingPool
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

def uniqueSideOmitted (om : A→Bool) (z : Fin 3→A×A) (l : Fin 2) : Prop :=
  ∃ s,poolOmitted om z s ∧ (∀ t,poolOmitted om z t→t=s) ∧ s 0=l

theorem omitted_pool_forces_split (om : A→Bool) (z : Fin 3→A×A)
    (P : ∀ j,¬(om (z j).1=true ∧ om (z j).2=true)) (s : Fin 3→Fin 2) (O : poolOmitted om z s) :
    ∀ j,om (z j).1≠om (z j).2 := by
  intro j
  have T := O j
  by_cases S : s j=0
  · have V : om (z j).1=true := by simpa [oriented,S] using T
    intro E
    exact P j ⟨V,E.symm.trans V⟩
  · have V : om (z j).2=true := by simpa [oriented,S] using T
    intro E
    exact P j ⟨E.trans V,V⟩

/-- Literal S10 v_l is a sum over all eight orientations. On union
presence that sum counts the unique omitting orientation only once. -/
theorem actual_s10_orientation_sum (q : (Fin 3→A×A)→ℝ) (T : (Fin 3→A×A)→Bool)
    (om : A→Bool) (l : Fin 2) (P : ∀ z,0<q z→T z=true→
      ∀ j,¬(om (z j).1=true ∧ om (z j).2=true)) (q0 : ∀ z,0≤q z) :
    (∑ s : Fin 3→Fin 2,oneReturnEvent q (fun z=>T z=true ∧ s 0=l ∧ poolOmitted om z s)) =
      oneReturnEvent q (fun z=>T z=true ∧ uniqueSideOmitted om z l) := by
  classical
  unfold oneReturnEvent
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rcases eq_or_lt_of_le (q0 z) with Z|Z
  · simp [←Z]
  by_cases R : T z=true
  · by_cases E : ∃ s,poolOmitted om z s
    · obtain ⟨s,O⟩ := E
      obtain ⟨a,B,uniq⟩ := literal_single_omitting_pool om z (omitted_pool_forces_split om z (P z Z R) s O)
      have U : uniqueSideOmitted om z l ↔ a 0=l := by
        constructor
        · rintro ⟨s,S,_,H⟩
          rw [uniq s S] at H
          exact H
        · exact fun H=>⟨a,B,uniq,H⟩
      rw [sum_eq_single a]
      · have B' : poolOmitted om z a := B
        by_cases L : a 0=l <;> simp [R,B',U,L]
      · intro b _ h
        have J : ¬poolOmitted om z b := fun W=>h (uniq b W)
        simp [J]
      · simp
    · push_neg at E
      have U : ¬uniqueSideOmitted om z l := fun h=>by
        obtain ⟨s,S,_,_⟩ := h
        exact E s S
      simp [E,U]
  · simp [R]

theorem entropy_stock_nonnegative_dominates {u v w : ℝ}
    (U : 0≤u) (V : 0≤v) (VW : v≤w) (W : u+w≤1) :
    max 0 (bitEntropy (u+v)-bitEntropy u) ≤
      bitEntropy (u+v)-min (bitEntropy u) (bitEntropy (u+w)) := by
  have W0 := V.trans VW
  apply max_le
  · apply sub_nonneg.mpr
    by_cases WZ : w=0
    · have VZ : v=0 := le_antisymm (VW.trans_eq WZ) V
      simp [WZ,VZ]
    · have Wp := lt_of_le_of_ne W0 (Ne.symm WZ)
      let b := v/w
      have B0 : 0≤b := div_nonneg V W0
      have B1 : b≤1 := (div_le_one Wp).2 VW
      have UI : u∈Icc (0:ℝ) 1 := ⟨U,by linarith only [W,W0]⟩
      have UWI : u+w∈Icc (0:ℝ) 1 := ⟨add_nonneg U W0,W⟩
      have C := bit_entropy_concave.2 UI UWI (sub_nonneg.mpr B1) B0 (show 1-b+b=1 by ring)
      simp only [smul_eq_mul] at C
      have E : (1-b)*u+b*(u+w)=u+v := by
        dsimp [b]
        field_simp [WZ]
        <;> ring
      rw [E] at C
      have L := mul_le_mul_of_nonneg_left (min_le_left (bitEntropy u) (bitEntropy (u+w))) (sub_nonneg.mpr B1)
      have R := mul_le_mul_of_nonneg_left (min_le_right (bitEntropy u) (bitEntropy (u+w))) B0
      have A := add_le_add L R
      have I : (1-b)*min (bitEntropy u) (bitEntropy (u+w))+
          b*min (bitEntropy u) (bitEntropy (u+w))=min (bitEntropy u) (bitEntropy (u+w)) := by ring
      rw [I] at A
      exact A.trans C
  · exact sub_le_sub_left (min_le_left _ _) _

/-- Literal source S10 local summand on a normalized conditional return law.
The factor 1/3 and summations over sites and distinguished return are outside
this cell statement. -/
theorem actual_s10_local_stock_capture (q : (Fin 3→A×A)→ℝ) (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1)
    (T : (Fin 3→A×A)→Bool) (om : A→Bool) (l : Fin 2)
    (P : ∀ z,0<q z→T z=true→∀ j,¬(om (z j).1=true ∧ om (z j).2=true)) :
    let u := oneReturnEvent q (fun z=>T z=false)
    let w := oneReturnEvent q (fun z=>T z=true ∧ om (oriented (z 0) l)=true)
    let v := ∑ s : Fin 3→Fin 2,oneReturnEvent q (fun z=>T z=true ∧ s 0=l ∧ poolOmitted om z s)
    max 0 (bitEntropy (u+v)-bitEntropy u) ≤
      bitEntropy (u+v)-min (bitEntropy u) (bitEntropy (u+w)) := by
  dsimp only
  rw [actual_s10_orientation_sum q T om l P q0]
  apply entropy_stock_nonnegative_dominates
  · exact event_nonneg q q0 _
  · exact event_nonneg q q0 _
  · apply event_mono q q0
    rintro z ⟨R,s,O,_,S⟩
    exact ⟨R,by simpa [S] using O 0⟩
  · have A := FranklV22YZExteriorActualMarkedSingleReturn.event_disjoint_add q
      (fun z=>T z=false) (fun z=>T z=true ∧ om (oriented (z 0) l)=true)
      (fun z L R=>by simp [L] at R)
    rw [←A]
    exact event_le_one q q0 q1 _

open FranklV22YZExteriorActualMarkedSingleReturn

/-- S10 capture at each realized marked predecessor cell. The input is
the actual normalized conditional return law of that cell. The marked
event is identified with the original sum of orientations, not substituted
for it by a probability bound. -/
theorem actual_s10_marked_local_capture (q : (Fin 3→A×A)→ℝ)
    (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1) (T : (Fin 3→A×A)→Bool)
    (om : A→Bool) (eps U : ℝ) (x : A→ℝ) (l : Fin 2)
    (P : ∀ z,0<q z→T z=true→∀ j,¬(om (z j).1=true ∧ om (z j).2=true))
    (Mark : ∀ z,0<q z→∀ j,marked eps U x (z j))
    (High : ∀ z,0<q z→selectedHighSide eps U x (z 0)=l) :
    let u := oneReturnEvent q (fun z=>T z=false)
    let w := oneReturnEvent q (fun z=>T z=true ∧ om (oriented (z 0) l)=true)
    let v := oneReturnEvent q (fun z=>T z=true ∧
      ∀ j,if j=0 then highSole eps U x om (z j) else markedSplit eps U x om (z j))
    let vL := ∑ s : Fin 3→Fin 2,oneReturnEvent q (fun z=>T z=true ∧ s 0=l ∧ poolOmitted om z s)
    v=vL ∧ max 0 (bitEntropy (u+v)-bitEntropy u) ≤
      bitEntropy (u+vL)-min (bitEntropy u) (bitEntropy (u+w)) := by
  dsimp only
  have E :
    oneReturnEvent q (fun z=>T z=true ∧
      ∀ j,if j=0 then highSole eps U x om (z j) else markedSplit eps U x om (z j)) =
    ∑ s : Fin 3→Fin 2,oneReturnEvent q (fun z=>T z=true ∧ s 0=l ∧ poolOmitted om z s) := by
    rw [actual_s10_orientation_sum q T om l P q0]
    unfold oneReturnEvent
    apply sum_congr rfl
    intro z _
    rcases eq_or_lt_of_le (q0 z) with Z|Z
    · simp [←Z]
    by_cases R : T z=true
    · have V := actual_s10_singled_event_iff eps U x om z (Mark z Z) (P z Z R)
      unfold singledOmittingPool at V
      rw [High z Z] at V
      change uniqueSideOmitted om z l ↔ _ at V
      by_cases J : uniqueSideOmitted om z l
      · simp [R,J,V.mp J]
      · have N : ¬(∀ j,if j=0 then highSole eps U x om (z j) else markedSplit eps U x om (z j)) :=
          fun K=>J (V.mpr K)
        simp only [R,true_and,N,J,if_false]
    · simp [R]
  refine ⟨E,?_⟩
  rw [E]
  exact actual_s10_local_stock_capture q q0 q1 T om l P

end FranklV22YZExteriorS10Capture
#print axioms FranklV22YZExteriorS10Capture.actual_s10_orientation_sum
#print axioms FranklV22YZExteriorS10Capture.actual_s10_local_stock_capture
#print axioms FranklV22YZExteriorS10Capture.actual_s10_marked_local_capture

