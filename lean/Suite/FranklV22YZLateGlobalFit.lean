import Suite.FranklV22YZLateActualFitClosed

namespace FranklV22YZLateGlobalFit
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualFitKernel

private theorem entropy_secant_at_zero {x y : ℝ} (X : x∈Set.Icc (0:ℝ) 1) (Y : y∈Set.Icc (0:ℝ) 1) :
    x*bitEntropy y≤bitEntropy (x*y) := by
  have H := FranklV10MaskedBase.bit_entropy_concave.2
    (show y∈Set.Icc (0:ℝ) 1 from Y) (show (0:ℝ)∈Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    X.1 (sub_nonneg.mpr X.2) (show x+(1-x)=1 by ring)
  simpa only [smul_eq_mul,mul_zero,add_zero,bitEntropy_eq_bin,binEntropy_zero] using H

theorem cross_with_actual_fit {I : Type*} [Fintype I]
    (a t c : ℝ) (w x : I→ℝ)
    (A : a∈Set.Icc (0:ℝ) 1) (T : t∈Set.Ioc (0:ℝ) 1)
    (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Set.Icc (0:ℝ) 1)
    (hm : ∑ i,w i*x i=c) (ht : ∑ i,w i*bitEntropy (x i)=c*A0 t) :
    a*c*A0 (a*t)≤∑ i,w i*bitEntropy (a*x i) := by
  have E (z : ℝ) : z*A0 z=bitEntropy z := by
    by_cases Z : z=0
    · simp [Z,bitEntropy_eq_bin]
    · unfold A0; field_simp [Z]
  by_cases J : t=1
  · subst t
    have H : a*c*A0 (a*1)=c*bitEntropy a := by rw [mul_one,mul_comm a c,mul_assoc,E]
    rw [H,←hm,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _=>by
      rw [mul_assoc,mul_comm a (x i)]
      exact mul_le_mul_of_nonneg_left (entropy_secant_at_zero (hx i) A) (hw i)
  · have H := mul_le_mul_of_nonneg_left
      (fitted_cross_kernel a t c w x A ⟨T.1,lt_of_le_of_ne T.2 J⟩ hw hx hm ht) A.1
    rw [Finset.mul_sum,←mul_assoc] at H
    have F (i : I) : a*(w i*x i*A0 (a*x i))=w i*bitEntropy (a*x i) := by rw [←E]; ring
    simpa only [F] using H

theorem true_S29_global_independent_fit {C I : Type*} [Fintype C] [Fintype I]
    (v c t : C→ℝ) (w q : C→I→ℝ)
    (hv0 : ∀ j,0≤v j) (hw0 : ∀ j i,0≤w j i)
    (hq : ∀ j i,q j i∈Set.Icc (0:ℝ) 1) (ht : ∀ j,t j∈Set.Ioc (0:ℝ) 1)
    (hm : ∀ j, ∑ i,w j i*q j i=c j)
    (fit : ∀ j, ∑ i,w j i*bitEntropy (q j i)=c j*A0 (t j)) :
    (∑ j,∑ k,(v j*c j)*(v k*c k)*A0 (t j*t k))≤
      ∑ j,v j*(∑ k,v k*(∑ i,w j i*(∑ l,w k l*bitEntropy (q j i*q k l)))) := by
  have C0 (k : C) : 0≤c k := by rw [←hm k]; exact Finset.sum_nonneg fun i _=>mul_nonneg (hw0 k i) (hq k i).1
  have E (j k : C) :
      c j*c k*A0 (t j*t k)≤∑ i,w j i*(∑ l,w k l*bitEntropy (q j i*q k l)) := by
    have F (i : I) := cross_with_actual_fit (q j i) (t k) (c k) (w k) (q k)
      (hq j i) (ht k) (hw0 k) (hq k) (hm k) (fit k)
    have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (F i) (hw0 j i))
    have H := fitted_cross_kernel (t k) (t j) (c j) (w j) (q j)
    have V : c j*A0 (t k*t j)≤∑ i,w j i*q j i*A0 (t k*q j i) := by
      by_cases J : t j=1
      · have K := cross_with_actual_fit (t k) (t j) (c j) (w j) (q j)
          ⟨(ht k).1.le,(ht k).2⟩ (ht j) (hw0 j) (hq j) (hm j) (fit j)
        apply (mul_le_mul_left (ht k).1).1
        rw [←mul_assoc,Finset.mul_sum]
        have F (i : I) : t k*(w j i*q j i*A0 (t k*q j i))=w j i*bitEntropy (t k*q j i) := by
          by_cases Z : q j i=0
          · simp [Z,bitEntropy_eq_bin]
          · unfold A0; field_simp [Z,(ht k).1.ne']; ring
        simpa only [F] using K
      · exact H ⟨(ht k).1.le,(ht k).2⟩ ⟨(ht j).1,lt_of_le_of_ne (ht j).2 J⟩
          (hw0 j) (hq j) (hm j) (fit j)
    have U := mul_le_mul_of_nonneg_left V (C0 k)
    rw [Finset.mul_sum] at U
    have R (i : I) : c k*(w j i*q j i*A0 (t k*q j i))=w j i*(q j i*c k*A0 (q j i*t k)) := by
      rw [mul_comm (t k) (q j i)]
      ring
    have L : c k*(c j*A0 (t k*t j))=c j*c k*A0 (t j*t k) := by rw [mul_comm (t k) (t j)]; ring
    rw [L] at U
    simp only [R] at U
    exact U.trans S
  have J := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.univ) (fun k _=>mul_le_mul_of_nonneg_left (E j k) (hv0 k))) (hv0 j))
  have L (j k : C) : v j*(v k*(c j*c k*A0 (t j*t k)))=(v j*c j)*(v k*c k)*A0 (t j*t k) := by ring
  have Eq : (∑ j,v j*(∑ k,v k*(c j*c k*A0 (t j*t k))))=
      ∑ j,∑ k,(v j*c j)*(v k*c k)*A0 (t j*t k) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mul_sum,L]
  rw [Eq] at J
  exact J

end FranklV22YZLateGlobalFit
#print axioms FranklV22YZLateGlobalFit.true_S29_global_independent_fit
