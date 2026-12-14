import Suite.FranklV22YZB21PhysicalNormalization
namespace FranklV22YZB43PhysicalTransfer
open Set Finset
open FranklV22YZB21PhysicalNormalization (scalarFromReconstruction original_B41_exact_reconstructed_scalar)
open FranklV22YZB21MeanTransfer (original_B43_on_literal_B41_rhs)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZLateB18CountInterface (avg)

theorem original_B43_physical_fixed_arms {I J : Type*} [Fintype I] [Fintype J]
    (u x : I→ℝ) (v y : J→ℝ)
    (U0 : ∀ i,0≤u i) (V0 : ∀ j,0≤v j)
    (U1 : ∑ i,u i=1) (V1 : ∑ j,v j=1)
    (X : ∀ i,x i∈Ioc (0:ℝ) 1) (Y : ∀ j,y j∈Ioc (0:ℝ) 1)
    {m q : ℝ} (HM : m∈Icc (0.6112:ℝ) 0.640) (HQ : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q)
    (Urec : m*avg u (fun i=>1/x i)≤1) (Vrec : m*avg v (fun j=>1/y j)≤1)
    (K3 : S2 sourceS q/sourceS^2+5.90174328*(m-sourceS)≤S2 m q/m^2) :
    sourceS*avg u (fun i=>1/x i)≤1 ∧ sourceS*avg v (fun j=>1/y j)≤1 ∧
    scalarFromReconstruction u x v y sourceS q/sourceS^2+2.30*(m-sourceS)≤
      scalarFromReconstruction u x v y m q/m^2 := by
  have S : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have SM : sourceS≤m := by linarith only [HM.1,show sourceS=(0.6112:ℝ) by norm_num [sourceS]]
  have Umean : 0≤avg u (fun i=>1/x i) :=
    Finset.sum_nonneg fun i _=>mul_nonneg (U0 i) (div_nonneg zero_le_one (X i).1.le)
  have Vmean : 0≤avg v (fun j=>1/y j) :=
    Finset.sum_nonneg fun j _=>mul_nonneg (V0 j) (div_nonneg zero_le_one (Y j).1.le)
  refine ⟨(mul_le_mul_of_nonneg_right SM Umean).trans Urec,
    (mul_le_mul_of_nonneg_right SM Vmean).trans Vrec,?_⟩
  rw [original_B41_exact_reconstructed_scalar u x v y U1 V1 (fun i=>(X i).1) (fun j=>(Y j).1)
      S HQ (SM.trans MQ),
    original_B41_exact_reconstructed_scalar u x v y U1 V1 (fun i=>(X i).1) (fun j=>(Y j).1) HM HQ MQ]
  exact original_B43_on_literal_B41_rhs u x v y U0 V0 U1 V1 X Y S HM HQ SM MQ K3

end FranklV22YZB43PhysicalTransfer
#print axioms FranklV22YZB43PhysicalTransfer.original_B43_physical_fixed_arms
