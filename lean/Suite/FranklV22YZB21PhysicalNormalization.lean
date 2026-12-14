import Suite.FranklV22YZB21MeanTransfer
import Suite.FranklV22YZB20ZeroLive
namespace FranklV22YZB21PhysicalNormalization
open Set Finset
open FranklV22YZB21MeanTransfer (Γ)
open FranklV22YZB39ActualSlope (G anchored)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18CalibratedCountEndpoints (ellAt)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZB18LiteralIdentity (M)
open FranklV22YZLateB18CountInterface (avg)
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZB20ActualCommon (commonKernel)
open FranklV22YZB20ZeroLive (original_common_kernel_zero)

noncomputable def reconstruction {I : Type*} [Fintype I]
    (u x : I→ℝ) (m : ℝ) : Option I→ℝ
  | none => 1-m*avg u (fun i=>1/x i)
  | some i => m*u i/x i

def rate {I : Type*} (x : I→ℝ) : Option I→ℝ
  | none => 0
  | some i => x i

theorem reconstruction_sum {I : Type*} [Fintype I] (u x : I→ℝ) (m : ℝ) :
    ∑ i,reconstruction u x m i=1 := by
  rw [Fintype.sum_option]
  simp only [reconstruction,avg]
  have H : (∑ i,m*u i/x i) = m*∑ i,u i*(1/x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _=>by ring
  rw [H]
  ring

theorem reconstruction_nonnegative {I : Type*} [Fintype I]
    (u x : I→ℝ) (m : ℝ) (M0 : 0≤m)
    (U : ∀ i,0≤u i) (X : ∀ i,0<x i)
    (R : m*avg u (fun i=>1/x i)≤1) : ∀ i,0≤reconstruction u x m i := by
  intro i
  cases i with
  | none => exact sub_nonneg.mpr R
  | some i => exact div_nonneg (mul_nonneg M0 (U i)) (X i).le

theorem base_reconstructed_pair_identity {I J : Type*} [Fintype I] [Fintype J]
    (u x : I→ℝ) (v y : J→ℝ) (m : ℝ)
    (X : ∀ i,0<x i) (Y : ∀ j,0<y j)
    (f : ℝ→ℝ) :
    (∑ i : Option I,∑ j : Option J,reconstruction u x m i*reconstruction v y m j*f (rate x i*rate y j)) =
      f 0 + m^2*(∑ i,∑ j,u i*v j*((f (x i*y j)-f 0)/(x i*y j))) := by
  have H1 : (∑ i : Option I,∑ j : Option J,reconstruction u x m i*reconstruction v y m j*f 0)=f 0 := by
    simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,reconstruction_sum,one_mul]
  have H2 : (∑ i : Option I,∑ j : Option J,reconstruction u x m i*reconstruction v y m j*
        (f (rate x i*rate y j)-f 0)) =
      m^2*(∑ i,∑ j,u i*v j*((f (x i*y j)-f 0)/(x i*y j))) := by
    rw [Fintype.sum_option]
    simp only [rate,zero_mul,sub_self,mul_zero,sum_const_zero,zero_add]
    simp_rw [Fintype.sum_option]
    simp only [rate,mul_zero,sub_self,zero_add,reconstruction]
    simp only [mul_sum]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
    field_simp [(X i).ne',(Y j).ne']
    <;> ring
  simp only [mul_sub,Finset.sum_sub_distrib,H1] at H2
  linarith only [H2]

theorem original_product_energy_exact {I J : Type*} [Fintype I] [Fintype J]
    (u x : I→ℝ) (v y : J→ℝ) (m q : ℝ)
    (X : ∀ i,0<x i) (Y : ∀ j,0<y j) :
    (∑ i : Option I,∑ j : Option J,reconstruction u x m i*reconstruction v y m j*
      (M*bitEntropy (rate x i*rate y j)+φ (ellAt m q) (rate x i*rate y j))) =
        φ (ellAt m q) 0 + m^2*(∑ i,∑ j,u i*v j*(Γ m q (x i*y j))) := by
  have H := base_reconstructed_pair_identity u x v y m X Y
    (fun p=>M*bitEntropy p+φ (ellAt m q) p)
  have Z : bitEntropy 0=0 := by simp [bitEntropy,FranklV10Coupling.entropyTerm]
  simp only [Z,mul_zero,zero_add] at H
  rw [H]
  refine congrArg (fun z : ℝ=>φ (ellAt m q) 0+m^2*z) ?_
  refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
  unfold Γ G anchored A0
  ring

theorem original_common_energy_exact {I : Type*} [Fintype I]
    (u x : I→ℝ) {m q : ℝ} (X : ∀ i,0<x i)
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    (∑ i,reconstruction u x m i*commonKernel m q (rate x i)) =
      m^2*(∑ i,u i*(commonKernel m q (x i)/(m*x i))) := by
  have M0 : m≠0 := by linarith [M.1]
  rw [Fintype.sum_option]
  simp only [rate,original_common_kernel_zero M Q MQ,mul_zero,zero_add,reconstruction,mul_sum]
  refine sum_congr rfl fun i _=>?_
  field_simp [M0,(X i).ne']
  <;> ring

theorem original_reconstructed_mean {I : Type*} [Fintype I] (u x : I→ℝ)
    (X : ∀ i,0<x i) (U1 : ∑ i,u i=1) (m : ℝ) :
    (∑ i,reconstruction u x m i*rate x i)=m := by
  rw [Fintype.sum_option]
  simp only [rate,mul_zero,zero_add,reconstruction]
  have H : ∀ i,m*u i/x i*x i=m*u i := fun i=>div_mul_cancel₀ _ (X i).ne'
  simp_rw [H,←mul_sum,U1,mul_one]

theorem original_reconstructed_entropy_fit {I : Type*} [Fintype I] (u x : I→ℝ)
    (X : ∀ i,0<x i) (q m : ℝ) (Fit : ∑ i,u i*A0 (x i)=A0 q) :
    (∑ i,reconstruction u x m i*bitEntropy (rate x i))=m*A0 q := by
  have Z : bitEntropy 0=0 := by simp [bitEntropy,FranklV10Coupling.entropyTerm]
  rw [Fintype.sum_option]
  simp only [rate,Z,mul_zero,zero_add,reconstruction]
  have H : ∀ i,m*u i/x i*bitEntropy (x i)=m*(u i*A0 (x i)) := by intro i; unfold A0; ring
  simp_rw [H,←mul_sum,Fit]

open FranklV22YZB18LiteralIdentity (C β actualScalar commonBaseline)
open FranklV22YZB20ActualCommon (tplus)
open FranklV22YZLateS30RawAccount (originalK originalL)
open FranklV22YZB21ActualTwoRateFormula (S2 mass)
open FranklV22YZB21MeanTransfer (B41Ratio independentCorrection commonCorrection)

noncomputable def scalarFromReconstruction {I J : Type*} [Fintype I] [Fintype J]
    (u x : I→ℝ) (v y : J→ℝ) (m q : ℝ) :=
  actualScalar (fun s : Option I×Option J=>reconstruction u x m s.1*reconstruction v y m s.2)
    (fun s : Option I×Option J=>rate x s.1*rate y s.2) (φ (ellAt m q)) m (ellAt m q)
    (m*A0 q) (tplus m q)
    (((∑ i,reconstruction u x m i*commonKernel m q (rate x i))+
        (∑ j,reconstruction v y m j*commonKernel m q (rate y j)))/2)

theorem S2_energy_terms {m q : ℝ}
    (HM : m∈Icc (0.6112:ℝ) 0.640) (HQ : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    S2 m q = C (ellAt m q) m-β*(m*A0 q)+φ (ellAt m q) 0+m^2*Γ m q (q^2)+
     originalL*(originalK*m^2-(tplus m q)^2+m^2*(commonKernel m q q/(m*q))) := by
  let a := fun p=>M*bitEntropy p+φ (ellAt m q) p
  have Q0 : q≠0 := by linarith [HQ.1]
  have M0 : m≠0 := by linarith [HM.1]
  have Z : bitEntropy 0=0 := by simp [bitEntropy,FranklV10Coupling.entropyTerm]
  have EA :
      (∑ s : Bool×Bool,mass m q s.1*mass m q s.2*
          a (FranklV22YZB21ActualTwoRateFormula.rate q s.1*
             FranklV22YZB21ActualTwoRateFormula.rate q s.2)) =
        a 0+(m/q)^2*(a (q*q)-a 0) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,mass,FranklV22YZB21ActualTwoRateFormula.rate,
      Bool.false_eq_true,if_true,if_false,mul_zero,zero_mul]
    ring
  have EC :
      (∑ s : Bool,mass m q s*commonKernel m q (FranklV22YZB21ActualTwoRateFormula.rate q s)) =
       m^2*(commonKernel m q q/(m*q)) := by
    simp only [Fintype.sum_bool,mass,FranklV22YZB21ActualTwoRateFormula.rate,
      Bool.false_eq_true,if_true,if_false,original_common_kernel_zero HM HQ MQ,mul_zero,zero_add,add_zero]
    field_simp [M0,Q0]
    <;> ring
  unfold S2 actualScalar avg commonBaseline
  change C (ellAt m q) m-β*(m*A0 q)+(∑ s : Bool×Bool, _*a _)+_ = _
  rw [EA,EC]
  dsimp [a]
  rw [Z,mul_zero,zero_add]
  unfold Γ G anchored A0
  rw [←pow_two]
  field_simp [Q0]
  <;> ring

theorem original_B41_exact_reconstructed_scalar {I J : Type*} [Fintype I] [Fintype J]
    (u x : I→ℝ) (v y : J→ℝ)
    (U1 : ∑ i,u i=1) (V1 : ∑ j,v j=1) (X : ∀ i,0<x i) (Y : ∀ j,0<y j)
    {m q : ℝ} (HM : m∈Icc (0.6112:ℝ) 0.640) (HQ : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    scalarFromReconstruction u x v y m q/m^2=B41Ratio u x v y m q := by
  have M0 : m≠0 := by linarith [HM.1]
  unfold scalarFromReconstruction actualScalar avg
  rw [Fintype.sum_prod_type,original_product_energy_exact u x v y m q X Y,
    original_common_energy_exact u x X HM HQ MQ,original_common_energy_exact v y Y HM HQ MQ]
  unfold B41Ratio independentCorrection commonCorrection commonBaseline
  rw [S2_energy_terms HM HQ MQ]
  have N : (∑ i,∑ j,u i*v j*Γ m q (q^2))=Γ m q (q^2) := by
    simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,V1,U1,one_mul]
  simp only [mul_sub,Finset.sum_sub_distrib,N]
  field_simp [M0]
  <;> ring


end FranklV22YZB21PhysicalNormalization
#print axioms FranklV22YZB21PhysicalNormalization.original_product_energy_exact
#print axioms FranklV22YZB21PhysicalNormalization.original_common_energy_exact

#print axioms FranklV22YZB21PhysicalNormalization.original_B41_exact_reconstructed_scalar
