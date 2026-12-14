import Suite.FranklV22ShiftMinorantComplete
import Suite.FranklV22YZB18LiteralIdentity

namespace FranklV22YZB20CommonHinge
open Real Set Finset
open FranklV22ShiftKernelTail (K')
open FranklV22ShiftKernelJensen (kfun)
open FranklV22ShiftKernelGlue (minorant diagonal_gap)
open FranklV22ShiftMinorantComplete (defect_bound_sorted)
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22ShiftCommonCell (cell_minorant)
open FranklV22ShiftKernel (functional)
open FranklV22ShiftActualMinorant (K_nonneg_before)
open FranklV22YZLateS30RawAccount
open FranklV10MaskedConstants (bitEntropy)

structure Crossing (k t d : ℝ) : Prop where
  pos : 0<d
  upper : d<1
  value : kfun k (d*d)=t^2
  slope : K' k (d*d)≤0

theorem kfun_bitEntropy (k x : ℝ) : kfun k x=bitEntropy x-k*x := by
  unfold kfun
  rw [FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]

theorem actual_one_root_common_cell {I : Type*} [Fintype I] [DecidableEq I]
    (x p : I→ℝ) (k t d μ : ℝ) (X : ∀ i,x i∈Icc (0:ℝ) 1)
    (P : p∈meanSimplex x μ) (T : 0≤t) (C : Crossing k t d) :
    (∑ i,p i*minorant k t d (x i)) ≤
      (∑ i,∑ j,p i*p j*kfun k (x i*x j)) := by
  have H : 0≤functional (kfun k) x (minorant k t d ∘ x) p := by
    apply cell_minorant x (minorant k t d ∘ x) p k μ X P
    · intro i
      apply diagonal_gap
      intro Xi
      have hsa : d*d≤1 := by nlinarith [mul_nonneg C.pos.le (sub_nonneg.mpr C.upper.le)]
      rw [←pow_two]
      apply K_nonneg_before (mul_pos C.pos C.pos) hsa (sq_nonneg (x i))
        (by nlinarith [mul_nonneg (sub_nonneg.mpr Xi) (add_nonneg (X i).1 C.pos.le)])
      rw [C.value]
      positivity
    · intro i j
      rcases le_total (x i) (x j) with L|L
      · exact defect_bound_sorted C.pos C.upper T C.value C.slope (X i).1 L (X j).2
      · have H := defect_bound_sorted C.pos C.upper T C.value C.slope (X j).1 L (X i).2
        simpa only [FranklV22ShiftKernelTail.defect,add_comm,mul_comm (x j) (x i),Function.comp_apply] using H
  exact sub_nonneg.mp H

noncomputable def commonPrice (k tp tm dp dm δ x : ℝ) :=
  min (minorant k tp dp x+tp^2) (minorant k tm dm x+tm^2+δ*x)

theorem actual_two_root_common_cell {I : Type*} [Fintype I] [DecidableEq I]
    (x p : I→ℝ) (k tp tm dp dm δ b μ : ℝ) (X : ∀ i,x i∈Icc (0:ℝ) 1)
    (P : p∈meanSimplex x μ) (TP : 0≤tp) (TM : 0≤tm)
    (CP : Crossing k tp dp) (CM : Crossing k tm dm) (R : tm^2=tp^2-δ*b) :
    (∑ i,p i*commonPrice k tp tm dp dm δ (x i)) ≤
      (∑ i,∑ j,p i*p j*kfun k (x i*x j))-δ*max 0 (b-μ)+tp^2 := by
  classical
  by_cases H : b≤μ
  · have A := actual_one_root_common_cell x p k tp dp μ X P TP CP
    have K : ∑ i,p i*commonPrice k tp tm dp dm δ (x i) ≤ ∑ i,p i*(minorant k tp dp (x i)+tp^2) :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (min_le_left _ _) (P.1 i)
    rw [max_eq_left (sub_nonpos.mpr H)]
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,P.2.1,one_mul] at K
    linarith only [K,A]
  · have A := actual_one_root_common_cell x p k tm dm μ X P TM CM
    have K : ∑ i,p i*commonPrice k tp tm dp dm δ (x i) ≤
      ∑ i,p i*(minorant k tm dm (x i)+tm^2+δ*x i) :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (min_le_right _ _) (P.1 i)
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge H))]
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,P.2.1,one_mul] at K
    have KL : (∑ i,p i*(δ*x i))=δ*μ := by
      rw [←P.2.2,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    rw [KL,R] at K
    linarith only [K,A]

/-- S38(2) on the literal B.5/B.20 copied-cell weights and forecast rates.
The common variance and entropy are the existing physical history objects. -/
theorem actual_original_common_hinge {C I : Type*} [Fintype C] [Fintype I] [DecidableEq I]
    (v : C→ℝ) (w z : C→I→ℝ) (k tp tm dp dm δ m : ℝ)
    (V0 : ∀ c,0≤v c) (V1 : ∑ c,v c=1)
    (W0 : ∀ c i,0≤w c i) (W1 : ∀ c,∑ i,w c i=1)
    (Z : ∀ c i,z c i∈Icc (0:ℝ) 1)
    (TP : 0≤tp) (TM : 0≤tm) (CP : Crossing k tp dp) (CM : Crossing k tm dm)
    (R : tm^2=tp^2-δ*0.09) :
    k*m^2-tp^2+(∑ c,v c*(∑ i,w c i*commonPrice k tp tm dp dm δ (z c i))) ≤
      historyCommonU v w z-k*historyVar v w z m-δ*historyHinge v w z := by
  classical
  have Pair (c : C) : (∑ i,∑ j,w c i*w c j*kfun k (z c i*z c j)) =
      (∑ j,w c j*(∑ i,w c i*bitEntropy (z c i*z c j)))-k*(oneMean w z c)^2 := by
    simp_rw [kfun_bitEntropy,mul_sub,Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    · unfold oneMean
      calc
        _ = k*(∑ i,∑ j,(w c i*z c i)*(w c j*z c j)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
        _ = _ := by
          rw [pow_two,Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun _ _=>(Finset.mul_sum _ _ _).symm
  have H (c : C) :=
    actual_two_root_common_cell (z c) (w c) k tp tm dp dm δ 0.09 (oneMean w z c)
      (Z c) ⟨W0 c,W1 c,rfl⟩ TP TM CP CM R
  have Q := Finset.sum_le_sum (fun c (_ : c∈Finset.univ)=>
    mul_le_mul_of_nonneg_left (H c) (V0 c))
  simp_rw [Pair,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,V1,one_mul] at Q
  have factor (d : ℝ) (f : C→ℝ) : (∑ c,v c*(d*f c)) = d*(∑ c,v c*f c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  rw [factor k,factor δ] at Q
  unfold historyCommonU historyVar historyHinge
  linarith only [Q]

end FranklV22YZB20CommonHinge
#print axioms FranklV22YZB20CommonHinge.actual_original_common_hinge

