import Suite.FranklV22YZExteriorLiteralReceiptPriceBudget
import Suite.FranklV22YZExteriorPosting
import Suite.FranklV22YZExteriorActualMarkedSingleReturn

namespace FranklV22YZExteriorActualSingleOverflowBudget
open Finset Set FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorLiteralReceiptPriceBudget FranklV22YZExteriorPosting
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg event_le_one)
open FranklV22YZExteriorActualMarkedSingleReturn (event_disjoint_add)
open FranklV22YZLateS30RawPayments
open FranklV22YZEarlyCountCurvature (KL)
open scoped BigOperators
open Classical
variable {A C F K : Type*} [Fintype A] [Fintype C] [Fintype F] [Fintype K]

theorem event_positive_witness (p : A→ℝ) (p0 : ∀ a,0≤p a) (E : A→Prop) :
    0<oneReturnEvent p E ↔ ∃ a,E a ∧ 0<p a := by
  classical
  unfold oneReturnEvent
  constructor
  · intro H
    by_contra! B
    have Q := sum_nonpos (s:=univ) (f:=fun a=>if E a then p a else 0) (fun a _=>by
      by_cases J : E a
      · simpa [J] using B a J
      · simp [J])
    exact (not_lt_of_ge Q) H
  · rintro ⟨a,J,V⟩
    have H := single_le_sum (s:=univ) (f:=fun a=>if E a then p a else 0) (fun a _=>by
      by_cases B : E a <;> simp [B,p0 a]) (mem_univ a)
    simp only [J,if_true] at H
    exact V.trans_le H

theorem event_complement (p : A→ℝ) (p1 : ∑ a,p a=1) (E : A→Prop) :
    oneReturnEvent p E+oneReturnEvent p (fun a=>¬E a)=1 := by
  have H := event_disjoint_add p E (fun a=>¬E a) (fun a X NX=>NX X)
  have K : (fun a=>E a ∨ ¬E a)=(fun _=>True) := by funext a; exact propext ⟨fun _=>trivial,fun _=>Classical.em (E a)⟩
  rw [K] at H
  simpa [oneReturnEvent,p1] using H.symm

theorem actual_event_supported (p q : A→ℝ) (p0 : ∀ a,0≤p a) (q0 : ∀ a,0≤q a)
    (p1 : ∑ a,p a=1) (q1 : ∑ a,q a=1) (S : ∀ a,0<p a→0<q a) (E : A→Prop) :
    bernSupport (oneReturnEvent p E) (oneReturnEvent q E) := by
  constructor
  · intro H
    obtain ⟨a,J,K⟩ := (event_positive_witness p p0 E).mp H
    exact (event_positive_witness q q0 E).mpr ⟨a,J,S a K⟩
  · intro H
    have T := event_complement p p1 E
    have P : 0<oneReturnEvent p (fun a=>¬E a) := by linarith only [T,H]
    obtain ⟨a,J,K⟩ := (event_positive_witness p p0 _).mp P
    have Q := (event_positive_witness q q0 (fun a=>¬E a)).mpr ⟨a,J,S a K⟩
    have U := event_complement q q1 E
    linarith only [Q,U]

/-- One actual posterior factor of the exterior mark overflow, with the
coarse event chosen by an actual own-predecessor, and optional restriction
weights for other returns. The needed deterministic reference cap may be
taken from the physical own-predecessor reference calculation. -/
theorem actual_gated_single_overflow_paid (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (coarse : A→C) (fine : A→F) (down : F→C) (R : ∀ a,coarse a=down (fine a))
    (d : A) (next : A→K) (E : C→K→Prop) (δ : F→ℝ)
    (δ0 : ∀ f,0≤δ f) (δ1 : ∀ f,δ f≤1)
    (cap ref : ℝ) (C1 : cap<1) (SC : (1/2:ℝ)≤ref) (RC : ref<cap)
    (refBound : ∀ f,0<δ f → 0<commonMass p fine f →
       oneReturnEvent (commonLaw p coarse d (down f)) (fun a=>E (down f) (next a))≤ref) :
    (2*(cap-ref)/(ref*(1-ref))) *
      (∑ f,commonMass p fine f * (δ f*
        max 0 (oneReturnEvent (commonLaw p fine d f) (fun a=>E (down f) (next a))-cap))) ≤
      countReceiptInfo (commonMass p fine) (categoryLaw p fine d next)
            (fun f=>categoryLaw p coarse d next (down f)) := by
  rw [mul_sum]
  refine le_trans ?_ (actual_discounted_binary_price_budget p p0 p1 coarse fine down R d next E δ δ0 δ1)
  apply sum_le_sum
  intro f _
  let m := commonMass p fine f
  let P := commonLaw p fine d f
  let Q := commonLaw p coarse d (down f)
  let ev : A→Prop := fun a=>E (down f) (next a)
  let t := oneReturnEvent P ev
  let s := oneReturnEvent Q ev
  let k := 2*(cap-ref)/(ref*(1-ref))
  change k*(m*(δ f*max 0 (t-cap)))≤m*(δ f*KL t s)
  have m0 : 0≤m := (common_law_exact_factor p fine d p0 p1).1 f
  rcases le_iff_eq_or_lt.mp m0 with Z|M
  · simp [←Z]
  rcases le_iff_eq_or_lt.mp (δ0 f) with Z|D
  · simp [←Z]
  have P0 := (common_law_exact_factor p fine d p0 p1).2.2.1 f
  have Q0 := (common_law_exact_factor p coarse d p0 p1).2.2.1 (down f)
  have P1 := (common_law_exact_factor p fine d p0 p1).2.2.2.1 f
  have Q1 := (common_law_exact_factor p coarse d p0 p1).2.2.2.1 (down f)
  have PS (a : A) (U : 0<P a) : 0<Q a := by
    obtain ⟨D,V⟩ := (positive_common_support p p0 p1 fine d M a).mp U
    have H : coarse a=down f := by rw [R,D]
    have C0 : 0<commonMass p coarse (down f) := H ▸ common_receipt_mass_positive_of_witness p p0 coarse a V
    exact (positive_common_support p p0 p1 coarse d C0 a).mpr ⟨H,V⟩
  have TS : bernSupport t s := actual_event_supported P Q P0 Q0 P1 Q1 PS ev
  have T : t∈Icc (0:ℝ) 1 := ⟨event_nonneg P P0 ev,event_le_one P P0 P1 ev⟩
  have S : s∈Icc (0:ℝ) 1 := ⟨event_nonneg Q Q0 ev,event_le_one Q Q0 Q1 ev⟩
  have E : k*max 0 (t-cap)≤KL t s := by
    by_cases H : cap≤t
    · rw [max_eq_right (sub_nonneg.mpr H)]
      exact actual_B3_binary_KL_overflow_charge T SC RC H (refBound f D M) TS
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge H)),mul_zero]
      exact supported_binary_KL_nonnegative T S TS
  calc
    _ = m*(δ f*(k*max 0 (t-cap))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left E (δ0 f)) m0

end FranklV22YZExteriorActualSingleOverflowBudget
#print axioms FranklV22YZExteriorActualSingleOverflowBudget.actual_gated_single_overflow_paid
