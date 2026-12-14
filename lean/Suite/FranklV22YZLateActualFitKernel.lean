import Suite.FranklV22YZEarlyHingeContrast
import Suite.FranklV22YZEarlyRawTransfer

namespace FranklV22YZLateActualFitKernel
open Real Set Filter
open scoped Topology BigOperators
open FranklV22YZEarlyHingeContrast (L H H_pos L_pos pooledV V₁ V_deriv V₁_deriv)
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV10MaskedConstants (bitEntropy)

private theorem AA_mul (x : ℝ) : x*A0 x=bitEntropy x := by
  by_cases z : x=0
  · simp [z,bitEntropy,FranklV10Coupling.entropyTerm]
  · unfold A0
    field_simp [z]

private theorem V1_strictAnti {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    StrictAntiOn (V₁ a) (Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun x hx=>(V₁_deriv a x A hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(V₁_deriv a x A hx).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (H_pos A hx))
      (mul_pos (mul_pos A.1 (sub_pos.mpr hx.2)) (pow_pos (L_pos hx) _))

noncomputable def profileTangent (a t x : ℝ) :=
  A0 (a*x)-A0 (a*t)-(L (a*t)/(a*L t))*(A0 x-A0 t)

private theorem profileTangent_deriv {a t x : ℝ} (A : a∈Ioo (0:ℝ) 1) (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (profileTangent a t) ((-L x/x^2)*(V₁ a x-V₁ a t)) x := by
  have f : profileTangent a t =
      fun z=>pooledV a z-pooledV a t-V₁ a t*(A0 z-A0 t) := by
    funext z
    unfold profileTangent pooledV V₁
    ring
  rw [f]
  have H := (V_deriv a x A X).sub (hasDerivAt_const x (pooledV a t))
  have G := ((A0_derivative x X).sub (hasDerivAt_const x (A0 t))).const_mul (V₁ a t)
  convert H.sub G using 1
  unfold L
  ring

private theorem tangent_interior {a t x : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (T : t∈Ioo (0:ℝ) 1) (X : x∈Ioo (0:ℝ) 1) : 0≤profileTangent a t x := by
  have Z : profileTangent a t t=0 := by simp [profileTangent]
  rcases le_total x t with R|R
  · have G : AntitoneOn (profileTangent a t) (Icc x t) := by
      have H (z : ℝ) (hz : z∈Icc x t) : z∈Ioo (0:ℝ) 1 :=
        ⟨X.1.trans_le hz.1,hz.2.trans_lt T.2⟩
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun z hz=>(profileTangent_deriv (t:=t) A (H z hz)).continuousAt.continuousWithinAt
      · exact fun z hz=>(profileTangent_deriv (t:=t) A (H z (interior_subset hz))).differentiableAt.differentiableWithinAt
      · intro z hz
        have P := interior_subset hz
        rw [(profileTangent_deriv (t:=t) A (H z P)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos (H z P)).le) (sq_nonneg _))
          (sub_nonneg.mpr ((V1_strictAnti A).antitoneOn (H z P) T P.2))
    have N := G ⟨le_rfl,R⟩ ⟨R,le_rfl⟩ R
    rwa [Z] at N
  · have G : MonotoneOn (profileTangent a t) (Icc t x) := by
      have H (z : ℝ) (hz : z∈Icc t x) : z∈Ioo (0:ℝ) 1 :=
        ⟨T.1.trans_le hz.1,hz.2.trans_lt X.2⟩
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun z hz=>(profileTangent_deriv (t:=t) A (H z hz)).continuousAt.continuousWithinAt
      · exact fun z hz=>(profileTangent_deriv (t:=t) A (H z (interior_subset hz))).differentiableAt.differentiableWithinAt
      · intro z hz
        have P := interior_subset hz
        rw [(profileTangent_deriv (t:=t) A (H z P)).deriv]
        exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos (H z P)).le) (sq_nonneg _))
          (sub_nonpos.mpr ((V1_strictAnti A).antitoneOn T (H z P) P.1))
    have N := G ⟨le_rfl,R⟩ ⟨R,le_rfl⟩ R
    rwa [Z] at N

theorem actual_profile_tangent_nonnegative {a t x : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (T : t∈Ioo (0:ℝ) 1) (X : x∈Ioc (0:ℝ) 1) : 0≤profileTangent a t x := by
  rcases eq_or_lt_of_le X.2 with rfl|H
  · let S : Set ℝ := Ioo 0 1
    have hc : (1:ℝ)∈closure S := by
      dsimp [S]
      rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
      exact ⟨by norm_num,le_rfl⟩
    haveI : NeBot (𝓝[S] (1:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hc
    have CA (z : ℝ) (nz : z≠0) : ContinuousAt A0 z := by
      unfold A0 FranklV10MaskedConstants.bitEntropy
      have G := FranklV10Coupling.entropyTerm_continuous
      exact ((G.add (G.comp (continuous_const.sub continuous_id))).continuousAt).div continuousAt_id nz
    have H : ContinuousAt (fun z : ℝ=>A0 (a*z)) 1 := by
      have G : ContinuousAt A0 (a*(1:ℝ)) := by simpa using CA a A.1.ne'
      exact G.comp (continuousAt_const.mul continuousAt_id)
    have CV : ContinuousAt (profileTangent a t) 1 := by
      unfold profileTangent
      exact (H.sub continuousAt_const).sub
        (continuousAt_const.mul ((CA 1 one_ne_zero).sub continuousAt_const))
    apply ge_of_tendsto (x := 𝓝[S] (1:ℝ)) CV.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := S)] with z hz
    exact tangent_interior A T hz
  · exact tangent_interior A T ⟨X.1,H⟩

theorem fitted_cross_kernel {I : Type*} [Fintype I] (a t m : ℝ) (w x : I→ℝ)
    (A : a∈Icc (0:ℝ) 1) (T : t∈Ioo (0:ℝ) 1)
    (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc 0 1)
    (hm : ∑ i,w i*x i=m) (fit : ∑ i,w i*bitEntropy (x i)=m*A0 t) :
    m*A0 (a*t)≤∑ i,w i*x i*A0 (a*x i) := by
  by_cases Z : a=0
  · simp [Z,A0]
  by_cases R : a=1
  · subst a
    simp only [one_mul]
    exact le_of_eq (by rw [←fit]; simp_rw [mul_assoc,AA_mul])
  have A' : a∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne A.1 (Ne.symm Z),lt_of_le_of_ne A.2 R⟩
  have B (i : I) : 0≤w i*x i*profileTangent a t (x i) := by
    by_cases Y : x i=0
    · simp [Y]
    exact mul_nonneg (mul_nonneg (hw i) (hx i).1)
      (actual_profile_tangent_nonnegative A' T ⟨lt_of_le_of_ne (hx i).1 (Ne.symm Y),(hx i).2⟩)
  have H := Finset.sum_nonneg (s:=Finset.univ) fun i _=>B i
  have J : (∑ i,w i*x i*A0 (x i))=m*A0 t := by simpa only [mul_assoc,AA_mul] using fit
  have E (i : I) : w i*x i*profileTangent a t (x i)=
      w i*x i*A0 (a*x i)-(w i*x i)*A0 (a*t)-
      (L (a*t)/(a*L t))*(w i*x i*A0 (x i)-(w i*x i)*A0 t) := by
    unfold profileTangent
    ring
  simp only [E,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,J,hm,sub_self,mul_zero,sub_zero] at H
  exact sub_nonneg.mp H

theorem true_independent_fitted_product {I : Type*} [Fintype I] (t m : ℝ) (w x : I→ℝ)
    (T : t∈Ioo (0:ℝ) 1) (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc 0 1)
    (hm : ∑ i,w i*x i=m) (fit : ∑ i,w i*bitEntropy (x i)=m*A0 t) :
    m^2*A0 (t*t)≤∑ k,w k*(∑ i,w i*bitEntropy (x i*x k)) := by
  have m0 : 0≤m := by rw [←hm]; exact Finset.sum_nonneg fun i _=>mul_nonneg (hw i) (hx i).1
  have F (k : I) : x k*(m*A0 (x k*t))≤∑ i,w i*bitEntropy (x i*x k) := by
    have E := fitted_cross_kernel (x k) t m w x (hx k) T hw hx hm fit
    have II := mul_le_mul_of_nonneg_left E (hx k).1
    rw [Finset.mul_sum] at II
    have J (i : I) : x k*(w i*x i*A0 (x k*x i))=w i*bitEntropy (x i*x k) := by
      rw [mul_comm (x k) (x i),←AA_mul (x i*x k)]
      ring
    simpa only [J] using II
  have R := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>mul_le_mul_of_nonneg_left (F k) (hw k))
  have S := mul_le_mul_of_nonneg_left
    (fitted_cross_kernel t t m w x ⟨T.1.le,T.2.le⟩ T hw hx hm fit) m0
  rw [Finset.mul_sum,←mul_assoc,←pow_two] at S
  have L (k : I) : m*(w k*x k*A0 (t*x k))=w k*(x k*(m*A0 (x k*t))) := by
    rw [mul_comm t (x k)]; ring
  simp_rw [L] at S
  exact S.trans R

end FranklV22YZLateActualFitKernel
#print axioms FranklV22YZLateActualFitKernel.true_independent_fitted_product
