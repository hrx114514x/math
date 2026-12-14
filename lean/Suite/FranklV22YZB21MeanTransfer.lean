import Suite.FranklV22YZB39ActualSlope
import Suite.FranklV22YZB20Monotone
import Suite.FranklV22YZB21K3Mean
namespace FranklV22YZB21MeanTransfer
open Set Finset
open FranklV22YZB39ActualSlope (G original_B39_actual_anchored_count_bound)
open FranklV22YZB20ActualCommon (commonKernel)
open FranklV22YZB20Monotone (original_B41_same_arm_common_correction)
open FranklV22YZB18LiteralIdentity (M)
open FranklV22YZLateS30RawAccount (originalL)
open FranklV22YZEarlyRawTransfer (sourceT sourceΓ sourceS)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZB21ActualTwoRateFormula (S2)

noncomputable def Γ (m q p : ℝ) := M*A0 p+G m q p

noncomputable def independentCorrection {I J : Type*} [Fintype I] [Fintype J]
    (u x : I→ℝ) (v y : J→ℝ) (m q : ℝ) :=
  ∑ i,∑ j,u i*v j*(Γ m q (x i*y j)-Γ m q (q^2))

noncomputable def commonCorrection {I : Type*} [Fintype I]
    (u x : I→ℝ) (m q : ℝ) :=
  (∑ i,u i*(commonKernel m q (x i)/(m*x i)))-commonKernel m q q/(m*q)

noncomputable def B41Ratio {I J : Type*} [Fintype I] [Fintype J]
    (u x : I→ℝ) (v y : J→ℝ) (m q : ℝ) :=
  S2 m q/m^2+independentCorrection u x v y m q+
    originalL/2*(commonCorrection u x m q+commonCorrection v y m q)

theorem original_B41_count_correction_loss {I J : Type*} [Fintype I] [Fintype J]
    (u x : I→ℝ) (v y : J→ℝ)
    (U0 : ∀ i,0≤u i) (V0 : ∀ j,0≤v j)
    (U1 : ∑ i,u i=1) (V1 : ∑ j,v j=1)
    (X : ∀ i,x i∈Ioc (0:ℝ) 1) (Y : ∀ j,y j∈Ioc (0:ℝ) 1)
    {a b q : ℝ} (A : a∈Icc (0.6112:ℝ) 0.640) (B : b∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (AB : a≤b) :
    independentCorrection u x v y a q-3.6*(b-a) ≤ independentCorrection u x v y b q := by
  have Q0 : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have E := (original_B39_actual_anchored_count_bound A B Q
    ⟨sq_pos_of_pos Q0.1,pow_le_one₀ Q0.1.le Q0.2.le⟩ AB).2
  have EL (i : I) (j : J) : Γ a q (x i*y j)-Γ a q (q^2)-3.6*(b-a)≤
      Γ b q (x i*y j)-Γ b q (q^2) := by
    have P : x i*y j∈Ioc (0:ℝ) 1 := ⟨mul_pos (X i).1 (Y j).1,
      mul_le_one₀ (X i).2 (Y j).1.le (Y j).2⟩
    have D := (original_B39_actual_anchored_count_bound A B Q P AB).2
    unfold Γ
    linarith only [(abs_le.mp D).1,(abs_le.mp E).2]
  have W := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => Finset.sum_le_sum
    (fun j (_ : j∈Finset.univ) => mul_le_mul_of_nonneg_left (EL i j) (mul_nonneg (U0 i) (V0 j))))
  have N (c : ℝ) : (∑ i,∑ j,u i*v j*c)=c := by
    simp only [mul_assoc,←Finset.sum_mul,←Finset.mul_sum,U1,V1,one_mul]
  unfold independentCorrection
  simp only [mul_sub,Finset.sum_sub_distrib,N] at W ⊢
  exact W

theorem original_B43_on_literal_B41_rhs {I J : Type*} [Fintype I] [Fintype J]
    (u x : I→ℝ) (v y : J→ℝ)
    (U0 : ∀ i,0≤u i) (V0 : ∀ j,0≤v j)
    (U1 : ∑ i,u i=1) (V1 : ∑ j,v j=1)
    (X : ∀ i,x i∈Ioc (0:ℝ) 1) (Y : ∀ j,y j∈Ioc (0:ℝ) 1)
    {a b q : ℝ} (A : a∈Icc (0.6112:ℝ) 0.640) (B : b∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (AB : a≤b) (BQ : b≤q)
    (K3 : S2 a q/a^2+5.90174328*(b-a)≤S2 b q/b^2) :
    B41Ratio u x v y a q+2.30*(b-a)≤B41Ratio u x v y b q := by
  have H := original_B41_count_correction_loss u x v y U0 V0 U1 V1 X Y A B Q AB
  have U := original_B41_same_arm_common_correction u x U0 X A B Q AB BQ
  have V := original_B41_same_arm_common_correction v y V0 Y A B Q AB BQ
  have Co := mul_le_mul_of_nonneg_left (add_le_add U V)
    (show 0≤originalL/2 by norm_num [originalL,sourceT,sourceΓ,sourceS])
  change originalL/2*(commonCorrection u x a q+commonCorrection v y a q)≤
    originalL/2*(commonCorrection u x b q+commonCorrection v y b q) at Co
  unfold B41Ratio
  linarith only [H,Co,K3,sub_nonneg.mpr AB]

end FranklV22YZB21MeanTransfer
#print axioms FranklV22YZB21MeanTransfer.original_B43_on_literal_B41_rhs
