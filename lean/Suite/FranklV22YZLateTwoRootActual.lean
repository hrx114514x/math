import Suite.FranklV22YZLateTwoRootPrice
import Suite.FranklV22YZLateActualFitClosed

namespace FranklV22YZLateTwoRootActual
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualFitKernel
open FranklV22YZLateTwoRootPrice

theorem original_D2_actual_fitted_comparison {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w q : C→I→ℝ) (m k τ δ b : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j, ∑ i,w j i=1)
    (hq : ∀ j i,q j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*q j i)=m)
    (m0 : 0<m) (τ0 : 0<τ) (r : m^2*τ^2>δ*b) :
    let c : C→ℝ := fun j=>∑ i,w j i*q j i
    let u : C→ℝ := fun j=>∑ l,w j l*(∑ i,w j i*bitEntropy (q j i*q j l))
    let e : C→ℝ := fun j=>∑ i,w j i*bitEntropy (q j i)
    let variance := (∑ j,v j*(c j)^2)-m^2
    ∃ x : C→ℝ, (∀ j,x j∈Ioc (0:ℝ) 1 ∧ c j≤x j ∧ e j=c j*A0 (x j)) ∧
    (∑ j,v j*(c j/m))=1 ∧
    (∑ j,v j*(c j/m)*A0 (x j))=(∑ j,v j*e j)/m ∧
    m*(∑ j,v j*(c j/m)*(x j)⁻¹)≤1 ∧
    k-τ^2+(∑ j,v j*(c j/m)*twoBranch (x j/m) (A0 (x j*x j)-k) τ b δ m)≤
      ((∑ j,v j*u j)-k*variance-δ*(∑ j,v j*max 0 (b-c j)))/m^2 := by
  classical
  dsimp only
  let c : C→ℝ := fun j=>∑ i,w j i*q j i
  let u : C→ℝ := fun j=>∑ l,w j l*(∑ i,w j i*bitEntropy (q j i*q j l))
  let e : C→ℝ := fun j=>∑ i,w j i*bitEntropy (q j i)
  change (∑ j,v j*c j)=m at hm
  have c0 (j : C) : 0≤c j := Finset.sum_nonneg fun i _=>mul_nonneg (hw0 j i) (hq j i).1
  have E (j : C) : ∃ x∈Ioc (0:ℝ) 1, c j≤x ∧ e j=c j*A0 x := by
    by_cases Z : c j=0
    · refine ⟨1,⟨zero_lt_one,le_rfl⟩,by simpa [Z],?_⟩
      rw [Z,zero_mul]
      apply Finset.sum_eq_zero
      intro i _
      have F : w j i*q j i=0 := by
        have B := Finset.single_le_sum (s:=Finset.univ) (fun l _=>mul_nonneg (hw0 j l) (hq j l).1) (Finset.mem_univ i)
        change w j i*q j i≤c j at B
        rw [Z] at B
        exact le_antisymm B (mul_nonneg (hw0 j i) (hq j i).1)
      rcases mul_eq_zero.mp F with W|Q
      · rw [W,zero_mul]
      · rw [Q,bitEntropy_eq_bin,binEntropy_zero,mul_zero]
    · have cp : 0<c j := lt_of_le_of_ne (c0 j) (Ne.symm Z)
      obtain ⟨x,X,F⟩ := actual_cell_fit_exists (c j) (w j) (q j) cp (hw0 j) (hw j) (hq j) rfl
      exact ⟨x,⟨cp.trans_le X.1,X.2⟩,X.1,F⟩
  choose x hx xge hfit using E
  refine ⟨x,fun j=>⟨hx j,xge j,hfit j⟩,?_,?_,?_,?_⟩
  · calc
      (∑ j,v j*(c j/m))=(∑ j,v j*c j)/m := by simp only [Finset.sum_div,mul_div_assoc]
      _=1 := by rw [hm,div_self m0.ne']
  · have H (j : C) : v j*(c j/m)*A0 (x j)=v j*e j/m := by rw [hfit]; ring
    change (∑ j,v j*(c j/m)*A0 (x j))=(∑ j,v j*e j)/m
    simp only [H,Finset.sum_div]
  · have Q (j : C) : m*(v j*(c j/m)*(x j)⁻¹)≤v j := by
      calc
        _ = v j*(c j/x j) := by field_simp [m0.ne',(hx j).1.ne']; ring
        _ ≤ v j*1 := mul_le_mul_of_nonneg_left ((div_le_one (hx j).1).2 (xge j)) (hv0 j)
        _ = v j := mul_one _
    rw [Finset.mul_sum,←hv]
    exact Finset.sum_le_sum fun j _=>Q j
  · have root : 0<τ^2-δ*b/m^2 := by
      apply sub_pos.mpr
      apply (div_lt_iff₀ (pow_pos m0 _)).2
      simpa [mul_comm] using r
    have H := true_D2_size_biased_sum v c (fun j=>A0 (x j*x j)-k) x m τ b δ m0 τ0 root
      hv0 c0 xge (fun j=>(hx j).1) hv
    have Fit (j : C) : (c j)^2*A0 (x j*x j)≤u j :=
      true_fitted_closed_product (x j) (c j) (w j) (q j) (hx j) (hw0 j) (hq j) rfl (hfit j)
    have B (j : C) : v j*((c j/m)^2*(A0 (x j*x j)-k)+δ*min 0 (c j-b)/m^2) ≤
        (v j*u j-k*(v j*(c j)^2)-δ*(v j*max 0 (b-c j)))/m^2 := by
      have J : min 0 (c j-b)=-max 0 (b-c j) := by
        by_cases L : b≤c j
        · rw [min_eq_left (sub_nonneg.mpr L),max_eq_left (sub_nonpos.mpr L),neg_zero]
        · have L' := (le_of_not_ge L : c j≤b)
          rw [min_eq_right (sub_nonpos.mpr L'),max_eq_right (sub_nonneg.mpr L')]
          ring
      rw [J]
      apply (le_div_iff₀ (pow_pos m0 _)).2
      have Q := mul_le_mul_of_nonneg_left (Fit j) (hv0 j)
      field_simp [m0.ne']
      ring_nf at Q ⊢
      linarith
    have J := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>B j)
    simp only [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum] at J
    have Eq : k+( (∑ j,v j*u j)-k*(∑ j,v j*(c j)^2)-δ*(∑ j,v j*max 0 (b-c j)) )/m^2 =
      ((∑ j,v j*u j)-k*((∑ j,v j*(c j)^2)-m^2)-δ*(∑ j,v j*max 0 (b-c j)))/m^2 := by
      field_simp [m0.ne']
      ring
    change _ ≤ ((∑ j,v j*u j)-k*((∑ j,v j*(c j)^2)-m^2)-δ*(∑ j,v j*max 0 (b-c j)))/m^2
    rw [←Eq]
    linarith

end FranklV22YZLateTwoRootActual
#print axioms FranklV22YZLateTwoRootActual.original_D2_actual_fitted_comparison
