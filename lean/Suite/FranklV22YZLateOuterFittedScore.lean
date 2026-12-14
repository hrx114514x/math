import Suite.FranklV22YZLateOuterNumeratorBridge
import Suite.FranklV22YZLateGlobalFit
import Suite.FranklV22YZLateTwoRootActual

namespace FranklV22YZLateOuterFittedScore
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer
open FranklV22YZLatePhysicalBinomialReserve (xiMixed actual_mixed_xi_gt_072)
open FranklV22YZLateOuterNumerator (beta physicalOffset)
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZLateTwoRootActual
open FranklV22YZLateGlobalFit

noncomputable def indepWeight (m : ℝ) := (histPrice+xiMixed m)/sourceT

theorem exact_outer_indepWeight_pos {m : ℝ} (M : sourceS≤m) (U : m<1) :
    0 < indepWeight m := by
  have X := actual_mixed_xi_gt_072 (by norm_num [sourceS] at M ⊢; exact M) U
  unfold indepWeight
  exact div_pos (by linarith [histPrice_pos]) (by norm_num [sourceT])

theorem actual_B5_outer_fitted_formula {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ)
    (m q score k δ τ allowance : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Set.Icc (0:ℝ) 1)
    (M : sourceS≤m) (U : m<1) (τ0 : 0<τ) (R : m^2*τ^2>δ*0.09)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q) :
    let c : C→ℝ := fun j=>∑ i,w j i*z j i
    let e := ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))
    let u := ∑ j,v j*(∑ l,v l*(∑ i,w j i*(∑ a,w l a*bitEntropy (z j i*z l a))))
    let uc := ∑ j,v j*(∑ l,w j l*(∑ i,w j i*bitEntropy (z j i*z j l)))
    let vc := (∑ j,v j*(c j)^2)-m^2
    let hinge := ∑ j,v j*max 0 (0.09-c j)
    (indepWeight m*u+sourceΓ*(uc-k*vc-δ*hinge)-beta*e-physicalOffset allowance m≤score/sourceT) →
    ∃ x p : C→ℝ, (∀ j,x j∈Set.Ioc (0:ℝ) 1 ∧ 0≤p j) ∧
      (∑ j,p j)=1 ∧ (∑ j,p j*A0 (x j))=A0 q ∧ m*(∑ j,p j*(x j)⁻¹)≤1 ∧
      indepWeight m*(∑ j,∑ l,p j*p l*A0 (x j*x l))+
      sourceΓ*(k-τ^2+∑ j,p j*twoBranch (x j/m) (A0 (x j*x j)-k) τ 0.09 δ m)-
      beta*A0 q/m-physicalOffset allowance m/m^2 ≤ score/(sourceT*m^2) := by
  classical
  dsimp only
  intro score_bound
  have m0 : 0<m := (by norm_num [sourceS] : 0<sourceS).trans_le M
  let c : C→ℝ := fun j=>∑ i,w j i*z j i
  let e : C→ℝ := fun j=>∑ i,w j i*bitEntropy (z j i)
  let uc := ∑ j,v j*(∑ l,w j l*(∑ i,w j i*bitEntropy (z j i*z j l)))
  let u := ∑ j,v j*(∑ l,v l*(∑ i,w j i*(∑ a,w l a*bitEntropy (z j i*z l a))))
  let V := (∑ j,v j*(c j)^2)-m^2
  let hinge := ∑ j,v j*max 0 (0.09-c j)
  change indepWeight m*u+sourceΓ*(uc-k*V-δ*hinge)-beta*(∑ j,v j*e j)-physicalOffset allowance m
    ≤score/sourceT at score_bound
  have Ew : ∑ j,v j*e j=m*A0 q := he
  obtain ⟨x,X,S,E,J,D⟩ := original_D2_actual_fitted_comparison
    v w z m k τ δ 0.09 hv0 hv hw0 hw hz hm m0 τ0 R
  let p : C→ℝ := fun j=>v j*(c j/m)
  have c0 (j : C) : 0≤c j := Finset.sum_nonneg fun i _=>mul_nonneg (hw0 j i) (hz j i).1
  refine ⟨x,p,fun j=>⟨(X j).1,mul_nonneg (hv0 j) (div_nonneg (c0 j) m0.le)⟩,S,?_,J,?_⟩
  · change ∑ j,p j*A0 (x j)=A0 q
    have E' : ∑ j,p j*A0 (x j)=(∑ j,v j*e j)/m := E
    rw [E',Ew]
    field_simp [m0.ne']
  · have Fit := true_S29_global_independent_fit v c x w z hv0 hw0 hz
      (fun j=>(X j).1) (fun _=>rfl) (fun j=>(X j).2.2)
    change (∑ j,∑ l,(v j*c j)*(v l*c l)*A0 (x j*x l))≤u at Fit
    have F : (∑ j,∑ l,p j*p l*A0 (x j*x l))≤u/m^2 := by
      apply (le_div_iff₀ (pow_pos m0 _)).2
      rw [Finset.sum_mul]
      convert Fit using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      unfold p
      field_simp [m0.ne'] <;> ring_nf <;> simp
    have K := mul_le_mul_of_nonneg_left F (exact_outer_indepWeight_pos M U).le
    have G : 0≤sourceΓ := by norm_num [sourceΓ,sourceS]
    have D' : k-τ^2+(∑ j,p j*twoBranch (x j/m) (A0 (x j*x j)-k) τ 0.09 δ m)≤(uc-k*V-δ*hinge)/m^2 := D
    have L := mul_le_mul_of_nonneg_left D' G
    refine ((sub_le_sub_right (sub_le_sub_right (add_le_add K L) _) _).trans ?_).trans_eq
      (show score/sourceT/m^2=score/(sourceT*m^2) by ring)
    have Z := div_le_div_of_nonneg_right score_bound (sq_nonneg m)
    rw [Ew] at Z
    convert Z using 1
    field_simp [m0.ne']
    ring

end FranklV22YZLateOuterFittedScore
#print axioms FranklV22YZLateOuterFittedScore.actual_B5_outer_fitted_formula
