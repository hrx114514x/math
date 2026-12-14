import Suite.FranklV22YZLateS30LiteralPairedAccounting
import Suite.FranklV22YZLateS30LiteralIntercept

namespace FranklV22YZLateS30LiteralResidual
open Real Finset
open scoped BigOperators
open FranklV22YZEarlyRawTransfer (sourceθ)
open FranklV22YZLateS30RawAccount (originalR originalB lateScore)
open FranklV22YZLateS30LiteralPrefix
  (genuineEarlyPayment physicalHighPaired actual_B5_early_late_identity)
open FranklV22YZLateS30LiteralIntercept (literalC₀)

structure Local where
  m : ℝ
  variance : ℝ
  deltaEarly : ℝ
  deltaLate : ℝ
  earlyDefect : ℝ
  earlyHinge : ℝ
  commonHinge : ℝ
  independentEarly : ℝ
  independentLate : ℝ
  commonMask : ℝ
  traceDebit : ℝ
  pooled : ℝ

namespace Local
noncomputable def early (a : Local) :=
  genuineEarlyPayment a.deltaEarly a.earlyDefect a.earlyHinge a.commonHinge a.independentEarly a.traceDebit

noncomputable def late (a : Local) :=
  lateScore a.m a.variance a.deltaLate a.commonHinge a.independentLate a.commonMask a.pooled

noncomputable def shifted (a : Local) := a.late+0.00145

noncomputable def physical (a : Local) :=
  physicalHighPaired a.m a.variance a.deltaEarly a.deltaLate a.independentEarly
    a.independentLate a.commonMask a.traceDebit+originalR*a.pooled

theorem signed_local_identity (a : Local) :
    a.physical = a.early+originalR*a.shifted-(sourceθ*0.000072+originalR*0.00145) := by
  have E : a.early+originalR*a.late=a.physical+sourceθ*0.000072 :=
    actual_B5_early_late_identity a.m a.variance a.deltaEarly a.deltaLate a.earlyDefect
      a.earlyHinge a.commonHinge a.independentEarly a.independentLate a.commonMask a.traceDebit a.pooled
  unfold shifted
  linear_combination -E
end Local

noncomputable def paperIntercept : ℝ := literalC₀-sourceθ*0.000072-originalR*0.00145

noncomputable def positive (x : ℝ) := max 0 x
noncomputable def negativeOn (U : Prop) (x : ℝ) : ℝ := by
  classical
  exact if U then max 0 (-x) else 0

theorem sign_split_actual_domain (U : Prop) (x : ℝ) (H : ¬U→0≤x) :
    x=positive x-negativeOn U x := by
  classical
  unfold positive negativeOn
  by_cases u : U
  · rw [if_pos u]
    by_cases X : 0≤x
    · rw [max_eq_right X,max_eq_left (neg_nonpos.mpr X),sub_zero]
    · rw [max_eq_left (le_of_not_ge X),max_eq_right (neg_nonneg.mpr (le_of_not_ge X))]
      ring
  · rw [if_neg u,max_eq_right (H u),sub_zero]

section Public
variable {V S : Type*} [Fintype V] [Fintype S]

noncomputable def expect (law : V→S→ℝ) (f : V→S→ℝ) :=
  ∑ i,∑ j,law i j*f i j

theorem expect_add (law f g : V→S→ℝ) :
    expect law (fun i j=>f i j+g i j)=expect law f+expect law g := by
  unfold expect
  simp_rw [mul_add,Finset.sum_add_distrib]

theorem expect_sub (law f g : V→S→ℝ) :
    expect law (fun i j=>f i j-g i j)=expect law f-expect law g := by
  unfold expect
  simp_rw [mul_sub,Finset.sum_sub_distrib]

theorem expect_scale (law f : V→S→ℝ) (c : ℝ) :
    expect law (fun i j=>c*f i j)=c*expect law f := by
  unfold expect
  simp_rw [show ∀ i j,law i j*(c*f i j)=c*(law i j*f i j) by intro i j; ring,←Finset.mul_sum]

theorem expect_constant (law : V→S→ℝ) (h : ∀ i,∑ j,law i j=1) (c : ℝ) :
    expect law (fun _ _=>c)=(Fintype.card V:ℝ)*c := by
  unfold expect
  have E (i : V) : (∑ j,law i j*c)=c := by rw [←Finset.sum_mul,h,one_mul]
  change (∑ i,∑ j,law i j*c)=(Fintype.card V:ℝ)*c
  simp_rw [E]
  simp [nsmul_eq_mul]

theorem expected_physical_identity (law : V→S→ℝ) (h : ∀ i,∑ j,law i j=1)
    (a : V→S→Local) :
    expect law (fun i j=>(a i j).physical)=
      expect law (fun i j=>(a i j).early)+originalR*expect law (fun i j=>(a i j).shifted)-
      (Fintype.card V:ℝ)*(sourceθ*0.000072+originalR*0.00145) := by
  calc
    _ = expect law (fun i j=>(a i j).early+
        originalR*(a i j).shifted-(sourceθ*0.000072+originalR*0.00145)) := by
      simp_rw [Local.signed_local_identity]
    _ = _ := by rw [expect_sub,expect_add,expect_scale,expect_constant law h]

theorem expected_signed_domain (law : V→S→ℝ) (a : V→S→Local) (U : V→S→Prop)
    (Paid : ∀ i j,¬U i j→0≤(a i j).shifted) :
    expect law (fun i j=>(a i j).shifted)=
      expect law (fun i j=>positive (a i j).shifted)-
      expect law (fun i j=>negativeOn (U i j) (a i j).shifted) := by
  rw [←expect_sub]
  unfold expect
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun x=>law i j*x) (sign_split_actual_domain (U i j) (a i j).shifted (Paid i j))

/-- Literal Appendix B.5 (B.15). The physical capped high comparison
remains an explicit premise; it was not inferred from the lower-score
checks, nor is the paid domain assumed to be the entire experiment. -/
theorem original_B15_signed_residual
    (law : V→S→ℝ) (h : ∀ i,∑ j,law i j=1) (a : V→S→Local)
    (U : V→S→Prop) (Wad XiE I0 : ℝ)
    (Physical :
      literalC₀*(Fintype.card V:ℝ)+expect law (fun i j=>(a i j).physical)+Wad+originalB*(XiE+I0)≤0)
    (Paid : ∀ i j,¬U i j→0≤(a i j).shifted) :
    paperIntercept*(Fintype.card V:ℝ)+Wad+originalB*(XiE+I0)+
      expect law (fun i j=>(a i j).early)+originalR*expect law (fun i j=>positive (a i j).shifted)
    ≤ originalR*expect law (fun i j=>negativeOn (U i j) (a i j).shifted) := by
  rw [expected_physical_identity law h a,expected_signed_domain law a U Paid] at Physical
  unfold paperIntercept
  nlinarith only [Physical]

/-- The exact original paper threshold, with the physical comparison
still explicit. This asserts no separate paid-cover or H/E theorem. -/
theorem original_B15_literal_strict_bound
    (law : V→S→ℝ) (h : ∀ i,∑ j,law i j=1) (a : V→S→Local)
    (U : V→S→Prop) (Wad XiE I0 : ℝ) (N : 0 < Fintype.card V)
    (Physical :
      literalC₀*(Fintype.card V:ℝ)+expect law (fun i j=>(a i j).physical)+Wad+originalB*(XiE+I0)≤0)
    (Paid : ∀ i j,¬U i j→0≤(a i j).shifted) :
    (0.000036441047:ℝ)*(Fintype.card V:ℝ)+Wad+originalB*(XiE+I0)+
      expect law (fun i j=>(a i j).early)+originalR*expect law (fun i j=>positive (a i j).shifted)
    < originalR*expect law (fun i j=>negativeOn (U i j) (a i j).shifted) := by
  have K : (0.000036441047:ℝ)<paperIntercept :=
    FranklV22YZLateS30LiteralIntercept.original_B5_K4_intercept_enclosure.1
  have H := mul_lt_mul_of_pos_right K (Nat.cast_pos.mpr N : 0<(Fintype.card V:ℝ))
  have E := original_B15_signed_residual law h a U Wad XiE I0 Physical Paid
  linarith only [H,E]

end Public
end FranklV22YZLateS30LiteralResidual
#print axioms FranklV22YZLateS30LiteralResidual.original_B15_signed_residual

#print axioms FranklV22YZLateS30LiteralResidual.original_B15_literal_strict_bound
