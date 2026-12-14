import Suite.FranklV22YZEarlyLowerNumericCell
import Suite.FranklV22YZForecastReceiver

namespace FranklV22YZEarlyLowerCompleteAnalytic
open Real Set
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyOrientationVariational (KL_nonneg_exact)
open FranklV22YZEarlyOrientationCoarse (actual_cell_pinsker_with_endpoints)
open FranklV22YZEarlyOrientationSourceProof
open FranklV22YZEarlyOrientationNegativeTransfer
open FranklV22YZEarlyLowerNumericCell
open FranklV22YZEarlyRawTransfer

private theorem ratePair {a b : ℝ} (A : a∈Icc (0:ℝ) 1) (B : b∈Icc (0:ℝ) 1) :
    a*b∈Icc (0:ℝ) 1 ∧ (0≤(1-a)*(1-b)) ∧ (1-a)*(1-b)≤1-a*b := by
  refine ⟨⟨mul_nonneg A.1 B.1,(mul_le_of_le_one_right A.1 B.2).trans A.2⟩,
    mul_nonneg (sub_nonneg.mpr A.2) (sub_nonneg.mpr B.2),?_⟩
  nlinarith [mul_nonneg A.1 (sub_nonneg.mpr B.2),mul_nonneg B.1 (sub_nonneg.mpr A.2)]

theorem actual_cell_information_nonnegative {I J : Type*} [Fintype I] [Fintype J]
    (x : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ) (m : ℝ)
    (hM : m∈Ioo (0:ℝ) 1)
    (hx : ∀ i,x i∈Icc 0 1) (hv : ∀ j,0≤v j)
    (hcell : ∀ j i k,0≤cell j i k) (hcell1 : ∀ j,∑ k,∑ i,cell j i k=1) :
    let p (i k : I) := x i*x k
    let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
    let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
    let th (j : J) := bh j/(1-ph j)
    0≤∑ j,v j*((1-ph j)*KL (th j) (sourceρ m)) ∧
    0≤∑ j,v j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j)) := by
  let p (i k : I) := x i*x k
  let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
  let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
  let th (j : J) := bh j/(1-ph j)
  have hρ : sourceρ m∈Ioo (0:ℝ) 1 := by
    have D : 0<1+m := by linarith [hM.1]
    unfold sourceρ
    exact ⟨div_pos (sub_pos.mpr hM.2) D,(div_lt_iff₀ D).2 (by linarith [hM.1])⟩
  have pI (i k : I) : p i k∈Icc (0:ℝ) 1 := (ratePair (hx i) (hx k)).1
  have pH (j : J) : ph j∈Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun i _=>mul_nonneg (hcell j i k) (pI i k).1
    · calc
        ph j ≤ ∑ k,∑ i,cell j i k := by
          exact Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun i _=>
            mul_le_of_le_one_right (hcell j i k) (pI i k).2
        _ = 1 := hcell1 j
  have tI (j : J) : th j∈Icc (0:ℝ) 1 := by
    have B0 : 0≤bh j := Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun i _=>
      mul_nonneg (hcell j i k) (ratePair (hx i) (hx k)).2.1
    have B1 : bh j≤1-ph j := by
      calc
        bh j ≤ ∑ k,∑ i,cell j i k*(1-p i k) :=
          Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun i _=>
            mul_le_mul_of_nonneg_left (ratePair (hx i) (hx k)).2.2 (hcell j i k)
        _ = 1-ph j := by dsimp [ph]; simp_rw [mul_sub,Finset.sum_sub_distrib,mul_one,hcell1]
    constructor
    · exact div_nonneg B0 (sub_nonneg.mpr (pH j).2)
    · rcases eq_or_lt_of_le (sub_nonneg.mpr (pH j).2) with h|h
      · simp [th,←h]
      · exact (div_le_iff₀ h).2 (by simpa only [one_mul] using B1)
  constructor
  · exact Finset.sum_nonneg fun j _=>mul_nonneg (hv j)
      (mul_nonneg (sub_nonneg.mpr (pH j).2) (KL_nonneg_exact hρ (tI j)))
  · apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (hv j)
    let W (r : I×I) := cell j r.2 r.1
    let X (r : I×I) := p r.2 r.1
    have W1 : ∑ r,W r=1 := by simpa [W,Fintype.sum_prod_type] using hcell1 j
    have XM : ∑ r,W r*X r=ph j := by simp [W,X,ph,Fintype.sum_prod_type]
    have WK (r : I×I) : 0≤W r := hcell j r.2 r.1
    have T := actual_cell_pinsker_with_endpoints X W (ph j) WK W1 (fun r=>pI r.2 r.1) XM (pH j)
    have Z : 0≤∑ r,W r*KL (X r) (ph j) :=
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _=>mul_nonneg (WK r) (sq_nonneg _))).trans T
    simpa [W,X,Fintype.sum_prod_type] using Z

theorem fully_checked_lower_actual_bracket {I J : Type*} [Fintype I] [Fintype J]
    (q m : ℝ) (w x : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ) (BR : ℝ)
    (hm : 0.6112≤m) (hmq : m≤q) (hq : q≤0.8524)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (hx : ∀ i,x i∈Icc 0 1)
    (hmx : ∑ i,w i*x i=m)
    (he : ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q)
    (hv : ∀ j,0≤v j) (hcell : ∀ j i k,0≤cell j i k)
    (hcell1 : ∀ j,∑ k,∑ i,cell j i k=1)
    (hprod : ∀ i k,∑ j,v j*cell j i k=w i*w k)
    (hBR : 0≤BR) (P : ExactCell q m) :
    let e := m*bitEntropy q/q
    let ρ := sourceρ m
    let p (i k : I) := x i*x k
    let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
    let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
    let th (j : J) := bh j/(1-ph j)
    let α := ∑ j,v j*((1-ph j)*KL (th j) ρ)
    let g := ∑ j,v j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j))
    let H (a : ℝ) := ∑ j,v j*binEntropy
       (∑ k,∑ i,cell j i k*FranklV22YZEarlyCountSlope.kernel a (x i) (x k))
    let u := ∑ j,w j*(∑ i,w i*bitEntropy (x j*x i))
    0<paperEarlyDelta m e u (0.03*H (1/4)+0.97*H (1/8)) α g+
      0.01746*(bitEntropy m-e)+(∑ i,w i*(0.50*max 0 (0.09-x i)))+0.000072+BR := by
  have hQ : q∈Ioo (0.09:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hM : m∈Ioo (0:ℝ) 1 := ⟨by linarith,hmq.trans_lt hQ.2⟩
  have h30 : (0.30:ℝ)≤∑ i,w i*bitEntropy (x i) := by
    rw [he,bitEntropy_eq_bin,←FranklV22ShiftLateScalar.h_eq_bin]
    exact (FranklV22YZForecastReceiver.early_low_fit_floor q m (by linarith [hQ.1]) hq hm).le
  rcases P with P | ⟨r,k,P⟩
  · have I := actual_cell_information_nonnegative x v cell m hM hx hv hcell hcell1
    have J := actual_pooled_coarse_Jensen w x v cell hx hv hcell hcell1 hprod
    have H := exact_plain_lower_from_both_signs q m w x hQ hM hmq hx hw hw1 hmx he P
    dsimp only at I J ⊢
    exact H.trans_le (actual_earlyLaw_le_paper_early_bracket q m w x _ _ _ BR J I.1 I.2 hBR)
  · exact exact_original_lower_both_transfer_signs q m w x v cell BR hm hmq hq hw hw1 hx hmx he h30
      hv hcell hcell1 hprod r k hBR P

end FranklV22YZEarlyLowerCompleteAnalytic
#print axioms FranklV22YZEarlyLowerCompleteAnalytic.fully_checked_lower_actual_bracket
