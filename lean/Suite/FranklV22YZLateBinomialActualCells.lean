import Suite.FranklV22YZLateTrueBinomialContraction
import Suite.FranklV22YZEarlyLowerCompleteAnalytic
import Suite.FranklV10MaskedKLSum

namespace FranklV22YZLateBinomialActualCells
open Real Set
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyCountSlope (kernel)
open FranklV22YZLateActualGibbs (original_S28_true_binomial_contraction)
open FranklV22YZEarlyOrientationSourceProof (sourceρ)
open FranklV22YZLateBinomialEndpoints (w τ bg c0)
open FranklV22YZLatePhysicalBinomialReserve (xi xiMixed)
open FranklV22YZEarlyLowerCompleteAnalytic (actual_cell_information_nonnegative)
open FranklV22YZLateBinomialC0 (actual_c0_strict_lt_arm)
open FranklV10MaskedKLDefect (bernKL)
open FranklV10MaskedKLSum (mean_kl_entropy_gap)

private theorem KL_flip (x y : ℝ) : KL (1-x) (1-y)=KL x y := by simp [KL] <;> ring
private theorem bern_eq (x y : ℝ) : bernKL y x=KL x y := by
  unfold bernKL KL bitEntropy FranklV10Coupling.entropyTerm
  ring

private theorem cross_sum {I J : Type*} [Fintype I] [Fintype J]
    (w : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ) (p : I→I→ℝ)
    (P : ∀ i k,∑ j,v j*cell j i k=w i*w k) :
    (∑ j,v j*(∑ k,∑ i,cell j i k*p i k))=∑ k,w k*(∑ i,w i*p i k) := by
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_mul,P]
  ring

theorem true_original_S28_actual_pair_law {I J : Type*} [Fintype I] [Fintype J]
    (a m : ℝ) (μ x : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ)
    (M0 : 0.60≤m) (M1 : m<1) (A : a∈Ioo (0:ℝ) (1/2))
    (hx : ∀ i,x i∈Icc 0 1) (μ1 : ∑ i,μ i=1) (hmean : ∑ i,μ i*x i=m)
    (hv : ∀ j,0≤v j) (C0 : ∀ j i k,0≤cell j i k)
    (C1 : ∀ j,∑ k,∑ i,cell j i k=1)
    (prod : ∀ i k,∑ j,v j*cell j i k=μ i*μ k) :
    let p (i k : I) := x i*x k
    let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
    let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
    let th (j : J) := bh j/(1-ph j)
    let α := ∑ j,v j*((1-ph j)*KL (th j) (sourceρ m))
    let g := ∑ j,v j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j))
    let u := ∑ k,μ k*(∑ i,μ i*bitEntropy (p i k))
    let R (j : J) := 1-(∑ k,∑ i,cell j i k*kernel a (x i) (x k))
    (∑ j,v j*KL (R j) (w a m))≤xi a m*(bitEntropy (m*m)-u-g)+c0 a m*α := by
  let p (i k : I) := x i*x k
  let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
  let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
  let th (j : J) := bh j/(1-ph j)
  let α := ∑ j,v j*((1-ph j)*KL (th j) (sourceρ m))
  let g := ∑ j,v j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j))
  let u := ∑ k,μ k*(∑ i,μ i*bitEntropy (p i k))
  let R (j : J) := 1-(∑ k,∑ i,cell j i k*kernel a (x i) (x k))
  have pI (i k : I) : p i k∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hx i).1 (hx k).1,(mul_le_of_le_one_right (hx i).1 (hx k).2).trans (hx i).2⟩
  have phI (j : J) : ph j∈Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun i _=>mul_nonneg (C0 j i k) (pI i k).1
    · calc
        ph j ≤ ∑ k,∑ i,cell j i k := by
          exact Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun i _=>
            mul_le_of_le_one_right (C0 j i k) (pI i k).2
        _ = 1 := C1 j
  have bh0 (j : J) : 0≤bh j := Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun i _=>
    mul_nonneg (C0 j i k) (mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hx k).2))
  have bh1 (j : J) : bh j≤1-ph j := by
    calc
      bh j ≤ ∑ k,∑ i,cell j i k*(1-p i k) :=
        Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_left (by
          dsimp [p]
          nlinarith [mul_nonneg (hx i).1 (sub_nonneg.mpr (hx k).2),
            mul_nonneg (hx k).1 (sub_nonneg.mpr (hx i).2)]) (C0 j i k)
      _ = 1-ph j := by dsimp [ph]; simp_rw [mul_sub,Finset.sum_sub_distrib,mul_one,C1]
  have qτ (j : J) : 1-th j∈Icc (0:ℝ) 1 := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr (phI j).2) with h|h
    · simp [th,←h]
    · constructor
      · exact sub_nonneg.mpr ((div_le_iff₀ h).2 (by simpa only [one_mul] using bh1 j))
      · exact sub_le_self _ (div_nonneg (bh0 j) h.le)
  have τρ : 1-τ m=sourceρ m := by
    unfold τ sourceρ
    field_simp [show 1+m≠0 by linarith]
    ring
  have Rfactor (j : J) : R j=(1-ph j)*(1-a*(1-th j)) := by
    have Eq (i k : I) :
        kernel a (x i) (x k)=p i k+a*(1-p i k-(1-x i)*(1-x k)) := by
      unfold kernel p
      ring
    have E : (∑ k,∑ i,cell j i k*kernel a (x i) (x k))=
        ph j+a*(1-ph j-bh j) := by
      unfold ph bh
      simp_rw [Eq,mul_add,Finset.sum_add_distrib,show ∀ i k,cell j i k*
        (a*(1-p i k-(1-x i)*(1-x k)))=a*(cell j i k*(1-p i k-(1-x i)*(1-x k))) by intro i k; ring,
        ←Finset.mul_sum,mul_sub,mul_one,Finset.sum_sub_distrib,C1]
      ring
    unfold R
    rw [E]
    rcases eq_or_lt_of_le (sub_nonneg.mpr (phI j).2) with h|h
    · have H : bh j=0 := le_antisymm ((bh1 j).trans (le_of_eq h.symm)) (bh0 j)
      have Hp : ph j=1 := by linarith
      simp [H,Hp,th]
    · unfold th
      field_simp [h.ne'] <;> ring
  have sumB :
      (∑ j,v j*KL (R j) (w a m))≤
      xi a m*(∑ j,v j*KL (ph j) (m*m))+c0 a m*α := by
    have D (j : J) : KL (R j) (w a m)≤
        xi a m*KL (ph j) (m*m)+c0 a m*(1-ph j)*KL (th j) (sourceρ m) := by
      have Je : (1-ph j)∈Icc (0:ℝ) 1 :=
        ⟨sub_nonneg.mpr (phI j).2,sub_le_self _ (phI j).1⟩
      have G := original_S28_true_binomial_contraction M0 M1 A Je (qτ j)
      have Bg : bg m=1-m*m := rfl
      have U : τ m=1-sourceρ m := by linarith [τρ]
      rw [←Rfactor,Bg,KL_flip,U,KL_flip] at G
      exact G
    have I := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_left (D j) (hv j))
    convert I using 1
    unfold α
    simp_rw [mul_add,Finset.sum_add_distrib]
    rw [Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  have v1 : ∑ j,v j=1 := by
    have X := cross_sum μ v cell (fun _ _=>1) prod
    simpa only [mul_one,C1,μ1] using X
  have pavg : ∑ j,v j*ph j=m*m := by
    have X := cross_sum μ v cell p prod
    dsimp only [ph,p] at X ⊢
    rw [X]
    have P (k : I) : (∑ i,μ i*(x i*x k))=m*x k := by simp_rw [←mul_assoc,←Finset.sum_mul,hmean]
    simp_rw [P]
    calc
      (∑ k,μ k*(m*x k))=m*(∑ k,μ k*x k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hmean]
  have fit1 : (∑ j,v j*KL (ph j) (m*m))=bitEntropy (m*m)-∑ j,v j*bitEntropy (ph j) := by
    simpa only [bern_eq] using (mean_kl_entropy_gap Finset.univ v ph v1 pavg)
  have Ggap : g=(∑ j,v j*bitEntropy (ph j))-u := by
    have y (j : J) :
        (∑ k,∑ i,cell j i k*KL (p i k) (ph j))=
        bitEntropy (ph j) - ∑ k,∑ i,cell j i k*bitEntropy (p i k) := by
      let W (r : I×I) := cell j r.2 r.1
      let X (r : I×I) := p r.2 r.1
      have W1 : ∑ r,W r=1 := by simpa [W,Fintype.sum_prod_type] using C1 j
      have X1 : ∑ r,W r*X r=ph j := by simp [W,X,ph,Fintype.sum_prod_type]
      have D := mean_kl_entropy_gap Finset.univ W X W1 X1
      simpa [W,X,Fintype.sum_prod_type,bern_eq] using D
    unfold g
    simp_rw [y,mul_sub,Finset.sum_sub_distrib]
    rw [cross_sum μ v cell (fun i k=>bitEntropy (p i k)) prod]
  rw [fit1,show bitEntropy (m*m)-(∑ j,v j*bitEntropy (ph j))=bitEntropy (m*m)-u-g by rw [Ggap]; ring] at sumB
  exact sumB

theorem original_S28_mixed_actual_receiver_loss {I J : Type*} [Fintype I] [Fintype J]
    (m : ℝ) (μ x : I→ℝ) (v : J→ℝ) (cell : J→I→I→ℝ)
    (M0 : 0.60≤m) (M1 : m<1)
    (hx : ∀ i,x i∈Icc 0 1) (μ1 : ∑ i,μ i=1) (hmean : ∑ i,μ i*x i=m)
    (hv : ∀ j,0≤v j) (C0 : ∀ j i k,0≤cell j i k)
    (C1 : ∀ j,∑ k,∑ i,cell j i k=1)
    (prod : ∀ i k,∑ j,v j*cell j i k=μ i*μ k) :
    let p (i k : I) := x i*x k
    let ph (j : J) := ∑ k,∑ i,cell j i k*p i k
    let bh (j : J) := ∑ k,∑ i,cell j i k*((1-x i)*(1-x k))
    let th (j : J) := bh j/(1-ph j)
    let α := ∑ j,v j*((1-ph j)*KL (th j) (sourceρ m))
    let g := ∑ j,v j*(∑ k,∑ i,cell j i k*KL (p i k) (ph j))
    let u := ∑ k,μ k*(∑ i,μ i*bitEntropy (p i k))
    let R (a : ℝ) (j : J) := 1-(∑ k,∑ i,cell j i k*kernel a (x i) (x k))
    0.03*(∑ j,v j*KL (R (1/4) j) (w (1/4) m))+
      0.97*(∑ j,v j*KL (R (1/8) j) (w (1/8) m))≤
        xiMixed m*(bitEntropy (m*m)-u-g)+0.12875*α := by
  have B := true_original_S28_actual_pair_law (1/4) m μ x v cell M0 M1 (by norm_num)
    hx μ1 hmean hv C0 C1 prod
  have C := true_original_S28_actual_pair_law (1/8) m μ x v cell M0 M1 (by norm_num)
    hx μ1 hmean hv C0 C1 prod
  have H := actual_cell_information_nonnegative x v cell m ⟨by linarith,M1⟩ hx hv C0 C1
  dsimp only at B C H ⊢
  have W := mul_le_mul_of_nonneg_right (actual_c0_strict_lt_arm M0 M1
    (show (1/4:ℝ)∈Ioo 0 (1/2) by norm_num)).le H.1
  have Z := mul_le_mul_of_nonneg_right (actual_c0_strict_lt_arm M0 M1
    (show (1/8:ℝ)∈Ioo 0 (1/2) by norm_num)).le H.1
  unfold xiMixed
  linear_combination (0.03:ℝ)*(B+W)+(0.97:ℝ)*(C+Z)

end FranklV22YZLateBinomialActualCells
#print axioms FranklV22YZLateBinomialActualCells.true_original_S28_actual_pair_law

#print axioms FranklV22YZLateBinomialActualCells.original_S28_mixed_actual_receiver_loss
