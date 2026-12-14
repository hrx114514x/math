import Suite.FranklV22YZExteriorActualBinaryDataProcessing

namespace FranklV22YZExteriorLiteralConditionalCategory
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg)
open FranklV22YZExteriorActualBinaryDataProcessing
open FranklV22YZLateS30RawPayments (finiteKL countReceiptInfo)
open FranklV22YZEarlyCountCurvature (KL)
open scoped BigOperators
open Classical
variable {A C F K : Type*} [Fintype A] [Fintype C] [Fintype F] [Fintype K]

theorem positive_common_support (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (obs : A→C) (default : A) {c : C} (positive : 0<commonMass p obs c) (a : A) :
    0<commonLaw p obs default c a ↔ obs a=c ∧ 0<p a := by
  classical
  have H := (common_law_exact_factor p obs default p0 p1).2.2.2.2.1 c a
  constructor
  · intro U
    have A := mul_pos positive U
    rw [H] at A
    by_cases J : obs a=c <;> simp [commonJoint,J] at *
    exact A
  · rintro ⟨J,P⟩
    have A : 0<commonJoint p obs c a := by simpa [commonJoint,J] using P
    rw [←H] at A
    exact (mul_pos_iff.mp A).resolve_right (fun h=>not_lt_of_ge positive.le h.1) |>.2

theorem common_receipt_mass_positive_of_witness (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (obs : A→C) (a : A) (s : 0<p a) : 0<commonMass p obs (obs a) := by
  classical
  unfold commonMass
  have H : commonJoint p obs (obs a) a≤∑ x,commonJoint p obs (obs a) x :=
    single_le_sum (fun x _=>by by_cases J : obs x=obs a <;> simp [commonJoint,J,p0 x]) (mem_univ a)
  exact (show 0<commonJoint p obs (obs a) a from by simpa [commonJoint] using s).trans_le H

noncomputable def categoryLaw (p : A→ℝ) (obs : A→C) (default : A) (cat : A→K)
    (c : C) (k : K) : ℝ := oneReturnEvent (commonLaw p obs default c) (fun a=>cat a=k)

theorem push_category_event (q : A→ℝ) (cat : A→K) (E : K→Prop) :
    oneReturnEvent (fun k=>oneReturnEvent q (fun a=>cat a=k)) E =
      oneReturnEvent q (fun a=>E (cat a)) := by
  classical
  unfold oneReturnEvent
  have H (k : K) : (if E k then ∑ a,if cat a=k then q a else 0 else 0) =
      ∑ a,if E k then (if cat a=k then q a else 0) else 0 := by
    by_cases J : E k <;> simp [J]
  simp_rw [H]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (cat a)]
  · simp
  · intro b _ h
    by_cases J : E b <;> simp [J,h.symm]
  · simp

theorem categoryLaw_normalized (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (obs : A→C) (default : A) (cat : A→K) (c : C) :
    ∑ k,categoryLaw p obs default cat c k=1 := by
  have H := push_category_event (commonLaw p obs default c) cat (fun _=>True)
  have Q := (common_law_exact_factor p obs default p0 p1).2.2.2.1 c
  simpa [oneReturnEvent,categoryLaw,Q] using H

theorem categoryLaw_positive_iff (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (obs : A→C) (default : A) (cat : A→K) (c : C) (k : K) :
    0<categoryLaw p obs default cat c k ↔
      ∃ a,cat a=k ∧ 0<commonLaw p obs default c a := by
  classical
  have N := (common_law_exact_factor p obs default p0 p1).2.2.1 c
  unfold categoryLaw oneReturnEvent
  constructor
  · intro H
    by_contra! B
    have Q : (∑ a,if cat a=k then commonLaw p obs default c a else 0)≤0 :=
      sum_nonpos fun a _=>by
        by_cases J : cat a=k
        · simpa [J] using B a J
        · simp [J]
    exact (not_lt_of_ge Q) H
  · rintro ⟨a,J,A⟩
    have K := single_le_sum (s:=univ)
      (f:=fun a=>if cat a=k then commonLaw p obs default c a else 0)
      (fun v _=>by by_cases H : cat v=k <;> simp [H,N v]) (mem_univ a)
    simp only [J,if_true] at K
    exact A.trans_le K

/-- For positive fine cells of one actual law, project the preserved
next-pair categorical posterior to any genuine subset, and pay its full binary
KL by that cell's categorical conditional relative entropy. The projection
may depend on the coarse recorded predecessor. -/
theorem actual_fine_binary_receipt_charge (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (coarse : A→C) (fine : A→F) (down : F→C) (R : ∀ a,coarse a=down (fine a))
    (default : A) (next : A→K) (E : C→K→Prop) (f : F)
    (f0 : 0<commonMass p fine f) :
    KL (oneReturnEvent (commonLaw p fine default f) (fun a=>E (down f) (next a)))
       (oneReturnEvent (commonLaw p coarse default (down f)) (fun a=>E (down f) (next a))) ≤
      finiteKL (categoryLaw p fine default next f) (categoryLaw p coarse default next (down f)) := by
  let L := categoryLaw p fine default next f
  let Q := categoryLaw p coarse default next (down f)
  have L0 (k : K) : 0≤L k :=
    event_nonneg _ ((common_law_exact_factor p fine default p0 p1).2.2.1 f) _
  have Q0 (k : K) : 0≤Q k :=
    event_nonneg _ ((common_law_exact_factor p coarse default p0 p1).2.2.1 (down f)) _
  have L1 : ∑ k,L k=1 := categoryLaw_normalized p p0 p1 fine default next f
  have Q1 : ∑ k,Q k=1 := categoryLaw_normalized p p0 p1 coarse default next (down f)
  have supp (k : K) (A : 0<L k) : 0<Q k := by
    obtain ⟨a,J,B⟩ := (categoryLaw_positive_iff p p0 p1 fine default next f k).mp A
    obtain ⟨D,U⟩ := (positive_common_support p p0 p1 fine default f0 a).mp B
    have H : coarse a=down f := by rw [R,D]
    have C0 : 0<commonMass p coarse (down f) := H ▸ common_receipt_mass_positive_of_witness p p0 coarse a U
    have V := (positive_common_support p p0 p1 coarse default C0 a).mpr ⟨H,U⟩
    exact (categoryLaw_positive_iff p p0 p1 coarse default next (down f) k).mpr ⟨a,J,V⟩
  have M := actual_binary_data_processing L Q L0 Q0 L1 Q1 supp (E (down f))
  rw [←push_category_event (commonLaw p fine default f) next (E (down f)),
    ←push_category_event (commonLaw p coarse default (down f)) next (E (down f))]
  exact M

end FranklV22YZExteriorLiteralConditionalCategory
#print axioms FranklV22YZExteriorLiteralConditionalCategory.actual_fine_binary_receipt_charge
