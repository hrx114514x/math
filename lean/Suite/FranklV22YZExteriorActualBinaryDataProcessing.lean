import Suite.FranklV22YZExteriorPosting
import Suite.FranklV22YZExteriorActualMarkedReceiptTower

namespace FranklV22YZExteriorActualBinaryDataProcessing
open Real Finset
open FranklV22YZLateS30RawPayments
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg event_le_one)
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

/-- Finite log-sum on an arbitrary actual event, including empty support. -/
theorem actual_event_log_sum (S : Finset A) (p q : A→ℝ)
    (P0 : ∀ a,0≤p a) (Q0 : ∀ a,0≤q a) (supp : ∀ a,0<p a→0<q a) :
    let m := ∑ a ∈ S,p a
    let n := ∑ a ∈ S,q a
    m*(log m-log n)≤ ∑ a ∈ S,p a*(log (p a)-log (q a)) := by
  classical
  dsimp only
  let m := ∑ a ∈ S,p a
  let n := ∑ a ∈ S,q a
  have m0 : 0≤m := sum_nonneg fun a _=>P0 a
  have n0 : 0≤n := sum_nonneg fun a _=>Q0 a
  change m*(log m-log n)≤_
  rcases le_iff_eq_or_lt.mp m0 with Z|M
  · rw [←Z,zero_mul]
    apply sum_nonneg
    intro a A
    have J : p a≤m := single_le_sum (fun i _=>P0 i) A
    have E : p a=0 := le_antisymm (J.trans_eq Z.symm) (P0 a)
    simp [E]
  · have N : 0<n := by
      by_contra! NN
      have E : n=0 := le_antisymm NN n0
      have QZ (a : A) (aS : a∈S) : q a=0 :=
        le_antisymm ((single_le_sum (fun i _=>Q0 i) aS).trans_eq E) (Q0 a)
      have PZ (a : A) (aS : a∈S) : p a=0 :=
        le_antisymm (le_of_not_gt (fun h=>by simpa [QZ a aS] using supp a h)) (P0 a)
      have : m=0 := sum_eq_zero PZ
      exact M.ne' this
    have EI (a : A) :
        p a-(m/n)*q a≤ p a*((log (p a)-log (q a))-(log m-log n)) := by
      rcases le_iff_eq_or_lt.mp (P0 a) with Z|P
      · rw [←Z,zero_mul,zero_sub]
        exact neg_nonpos.mpr (mul_nonneg (div_nonneg M.le N.le) (Q0 a))
      · have Q := supp a P
        have H := log_le_sub_one_of_pos (mul_pos (div_pos Q P) (div_pos M N))
        rw [log_mul (div_pos Q P).ne' (div_pos M N).ne',log_div Q.ne' P.ne',log_div M.ne' N.ne'] at H
        have T := mul_le_mul_of_nonneg_left H P.le
        have E : p a*(q a/p a*(m/n)-1)=(m/n)*q a-p a := by
          field_simp [P.ne',N.ne'] <;> ring
        rw [E] at T
        have W : p a * (log (q a)-log (p a)+(log m-log n)) =
            -(p a*((log (p a)-log (q a))-(log m-log n))) := by ring
        rw [W] at T
        linarith only [T]
    have T := sum_le_sum (s:=S) (fun a _=>EI a)
    have EJ (a : A) : p a*((log (p a)-log (q a))-(log m-log n)) =
        p a*(log (p a)-log (q a))-p a*(log m-log n) := by ring
    simp_rw [EJ] at T
    rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←sum_mul] at T
    change m-(m/n)*n≤_ - m*(log m-log n) at T
    rw [div_mul_cancel₀ _ N.ne',sub_self] at T
    exact sub_nonneg.mp T

/-- Categorical relative entropy dominates the binary posteriors of any
event. Its comparison includes p(A)=0 or 1, without fictitious log mass. -/
theorem actual_binary_data_processing (p q : A→ℝ)
    (P0 : ∀ a,0≤p a) (Q0 : ∀ a,0≤q a) (P1 : ∑ a,p a=1) (Q1 : ∑ a,q a=1)
    (supp : ∀ a,0<p a→0<q a) (E : A→Prop) :
    KL (oneReturnEvent p E) (oneReturnEvent q E)≤finiteKL p q := by
  classical
  let S := univ.filter E
  let T := univ.filter (fun a=>¬E a)
  have PL (f : A→ℝ) : (∑ a∈S,f a)+(∑ a∈T,f a)=∑ a,f a := by
    unfold S T
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases H : E a <;> simp [H]
  have W (f : A→ℝ) : oneReturnEvent f E=∑ a∈S,f a := by
    unfold S oneReturnEvent
    rw [sum_filter]
  have P := PL p
  have Q := PL q
  rw [P1] at P
  rw [Q1] at Q
  have P' : 1-(∑ a∈S,p a)=∑ a∈T,p a := by linarith only [P]
  have Q' : 1-(∑ a∈S,q a)=∑ a∈T,q a := by linarith only [Q]
  have G := add_le_add (actual_event_log_sum S p q P0 Q0 supp) (actual_event_log_sum T p q P0 Q0 supp)
  rw [PL] at G
  unfold KL finiteKL
  simp only [W,P',Q']
  exact G

end FranklV22YZExteriorActualBinaryDataProcessing
#print axioms FranklV22YZExteriorActualBinaryDataProcessing.actual_binary_data_processing
