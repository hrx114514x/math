import Suite.FranklV22YZLateS30LiteralUnpaidDomain
import Suite.FranklV22YZLateS30LiteralResidual

namespace FranklV22YZLateS30LiteralLocalizedResidual
open Set Finset FranklV22YZLateS30LiteralResidual
open FranklV22YZLateS30LiteralUnpaidDomain (originalPaid actual_B9_negative_region)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateS30RawAccount (originalR originalB)
open FranklV22YZLateS30LiteralIntercept (literalC₀)

structure ActualFit where
  q : ℝ
  entropy : ℝ
  psi : ℝ
  twoRateAtS : Prop

def remaining (d : Local) (f : ActualFit) : Prop :=
  (0.629:ℝ)<f.q ∧ f.q<0.870 ∧ sourceS≤d.m ∧ d.m<0.64 ∧
    (0.350<f.entropy ∨ f.psi≤0.158)

theorem negative_mass_exactly_on_remaining
    (d : Local) (f : ActualFit)
    (M : sourceS≤d.m) (Q : f.q∈Set.Ioc (0:ℝ) 1) (Roof : f.q<0.91324)
    (Fit : f.entropy=d.m*A0 f.q) (E : (0.295:ℝ)<f.entropy)
    (FeatureStop : 0.350<f.entropy ∨ f.psi≤0.158)
    (Paid : originalPaid d.m f.q f.twoRateAtS→0≤d.shifted) :
    negativeOn (¬originalPaid d.m f.q f.twoRateAtS) d.shifted=
      negativeOn (remaining d f) d.shifted := by
  classical
  by_cases H : 0≤d.shifted
  · have N : max 0 (-d.shifted)=0 := max_eq_left (neg_nonpos.mpr H)
    simp [negativeOn,N]
  · have Neg : d.shifted<0 := lt_of_not_ge H
    have U : ¬originalPaid d.m f.q f.twoRateAtS := fun P=>not_lt_of_ge (Paid P) Neg
    obtain ⟨A,B,C,D⟩ := actual_B9_negative_region M Q Roof Fit E Paid Neg
    have V : remaining d f := ⟨A,B,C,D,FeatureStop⟩
    simp [negativeOn,U,V]

/-- Literal B.15 on the actual residual (fit, mean, feature) domain.
The original physical high-word inequality and the same record's
already-proved paid-case signs are explicit hypotheses. -/
theorem original_B15_residual_localized_by_B9
    {V S : Type*} [Fintype V] [Fintype S]
    (law : V→S→ℝ) (h : ∀ i,∑ j,law i j=1)
    (d : V→S→Local) (f : V→S→ActualFit) (Wad XiE I0 : ℝ) (N : 0 < Fintype.card V)
    (M : ∀ i j,sourceS≤(d i j).m) (Q : ∀ i j,(f i j).q∈Set.Ioc (0:ℝ) 1)
    (Roof : ∀ i j,(f i j).q<0.91324)
    (Fit : ∀ i j,(f i j).entropy=(d i j).m*A0 (f i j).q)
    (E : ∀ i j,(0.295:ℝ)<(f i j).entropy)
    (FeatureStop : ∀ i j,0.350<(f i j).entropy ∨ (f i j).psi≤0.158)
    (Physical : literalC₀*(Fintype.card V:ℝ)+expect law (fun i j=>(d i j).physical)+
      Wad+originalB*(XiE+I0)≤0)
    (Paid : ∀ i j,originalPaid (d i j).m (f i j).q (f i j).twoRateAtS → 0≤(d i j).shifted) :
    (0.000036441047:ℝ)*(Fintype.card V:ℝ)+Wad+originalB*(XiE+I0)+
      expect law (fun i j=>(d i j).early)+originalR*expect law (fun i j=>positive (d i j).shifted)
    < originalR*expect law (fun i j=>negativeOn (remaining (d i j) (f i j)) (d i j).shifted) := by
  classical
  let U := fun (i : V) (j : S)=>¬originalPaid (d i j).m (f i j).q (f i j).twoRateAtS
  have P : ∀ i j,¬U i j→0≤(d i j).shifted := fun i j K=>Paid i j (not_not.mp K)
  have H := original_B15_literal_strict_bound law h d U Wad XiE I0 N Physical P
  have F : ∀ i j,negativeOn (U i j) (d i j).shifted=
      negativeOn (remaining (d i j) (f i j)) (d i j).shifted := fun i j=>
    negative_mass_exactly_on_remaining (d i j) (f i j) (M i j) (Q i j) (Roof i j)
      (Fit i j) (E i j) (FeatureStop i j) (Paid i j)
  simpa only [F] using H

end FranklV22YZLateS30LiteralLocalizedResidual
#print axioms FranklV22YZLateS30LiteralLocalizedResidual.original_B15_residual_localized_by_B9
