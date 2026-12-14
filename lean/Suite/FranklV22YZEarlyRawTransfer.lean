import Suite.FranklV22YZEarlyCountSlopeFinal
import Suite.FranklV22YZEarlyHistoryTransport

namespace FranklV22YZEarlyRawTransfer
open scoped BigOperators
open Set Real
open FranklV22YZEarlyHingeContrast
open FranklV22YZEarlyCountSlope (excess poolH)
open FranklV22YZEarlyCountCurvature (mixedTangent mixedC)
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyTangent (A0)

noncomputable def sourceA : ℝ := (0.03*bitEntropy (1/4)+0.97*bitEntropy (1/8))/log 2
noncomputable def sourceS : ℝ := 0.61120
noncomputable def sourceT : ℝ := 9.55
noncomputable def sourceΓ : ℝ := 2*sourceS-1
noncomputable def sourceθ : ℝ := (1/2-sourceS*sourceS)/(sourceS-sourceS*sourceS)-0.014
noncomputable def sourceν : ℝ := (0.03*(1/4)+0.97*(1/8))*(1+sourceΓ)/sourceΓ-1
noncomputable def histPrice : ℝ := sourceT+sourceν-sourceA
noncomputable def referenceDiff : ℝ := bitEntropy (sourceS*sourceS)-bitEntropy sourceS
noncomputable def rank (x : ℝ) : ℝ :=
  bitEntropy (sourceθ*x+(1-sourceθ)*(x*x))-
  sourceθ*bitEntropy x-(1-sourceθ)*bitEntropy (x*x)
noncomputable def common (m e : ℝ) : ℝ :=
  sourceT*sourceΓ*(rank m-rank sourceS) +
    (1-2*sourceA+0.01746)*(bitEntropy m-e)-
    (sourceT+sourceν)*(e+referenceDiff)-bitEntropy m-
    (poolH sourceS sourceS-bitEntropy sourceS)+sourceA*bitEntropy (m*m)+0.000072
noncomputable def floor (m e : ℝ) : ℝ := max 0 (m*(1-m)-(bitEntropy m-e)/2)

noncomputable def fitted (q m : ℝ) : ℝ :=
  common m (m*bitEntropy q/q)+histPrice*(m/q)^2*bitEntropy (q*q)+
    (m/q)^2*poolH q q+2*(m/q)*(1-m/q)*poolH q 0+0.045*(1-m/q)
noncomputable def transfer (q m : ℝ) : ℝ :=
  histPrice*(m+q/L q*floor m (m*bitEntropy q/q))-
    2*(mixedTangent q 0+m*(mixedTangent q 1-mixedTangent q 0))+
    mixedC q*floor m (m*bitEntropy q/q)-0.50*hingeSharp 0.09 q

noncomputable def literalEarlyLaw {ι : Type*} [Fintype ι]
    (q m : ℝ) (w x : ι→ℝ) : ℝ :=
  common m (m*bitEntropy q/q)+
    histPrice*(∑ j,w j*(∑ i,w i*bitEntropy (x j*x i)))+
    (∑ j,w j*(∑ i,w i*poolH (x i) (x j)))+
    (∑ i,w i*(0.50*max 0 (0.09-x i)))

theorem bitEntropy_eq_bin (x : ℝ) : bitEntropy x=binEntropy x := by
  unfold bitEntropy FranklV10Coupling.entropyTerm
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  ring

theorem histPrice_pos : 0<histPrice := by
  have G : (0:ℝ)<log 2 := log_pos (by norm_num)
  have A : sourceA≤1 := by
    unfold sourceA
    apply (div_le_iff₀ G).2
    rw [bitEntropy_eq_bin,bitEntropy_eq_bin]
    have A₁ : binEntropy (1/4:ℝ)≤log 2 := binEntropy_le_log_two
    have A₂ : binEntropy (1/8:ℝ)≤log 2 := binEntropy_le_log_two
    linarith
  have N : -(1:ℝ)<sourceν := by norm_num [sourceν,sourceΓ,sourceS]
  unfold histPrice sourceT
  linarith

theorem actual_early_law_transport {ι : Type*} [Fintype ι] (q m : ℝ) (w x : ι→ℝ)
    (hq : q∈Ioo (0.09:ℝ) 1) (hM : m∈Ioo (0:ℝ) 1) (hmq : m≤q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (hfit : (∑ i,w i*bitEntropy (x i))=m*bitEntropy q/q) :
    fitted q m+transfer q m*excess q m w x ≤ literalEarlyLaw q m w x := by
  have Q : q∈Ioo (0:ℝ) 1 := ⟨by linarith [hq.1],hq.2⟩
  have D0 := (actual_law_contrast_bounds q m w x Q hx hw hw1 hm hfit).1
  have D : 0≤excess q m w x := D0
  have row (i : ι) : w i*x i*A0 (x i)=w i*bitEntropy (x i) := by
    unfold A0
    by_cases z : x i=0
    · simp [z,bitEntropy,FranklV10Coupling.entropyTerm]
    · field_simp <;> ring
  have he : ∑ i,w i*x i*A0 (x i)=m*A0 q := by
    simp_rw [row]
    simpa [A0,mul_div_assoc] using hfit
  have U := FranklV22YZEarlyHistoryTransport.actual_independent_history_gain q m w x Q hm hw hx he
  have V := FranklV22YZEarlyMoment.fitted_conditional_variance w x m hw hw1 hm hM hx
  rw [hfit] at V
  have v0 : 0≤∑ i,w i*(x i*(1-x i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (hx i).1 (sub_nonneg.mpr (hx i).2))
  have VF : floor m (m*bitEntropy q/q)≤∑ i,w i*(x i*(1-x i)) := max_le v0 V
  have HU :
      (m+q/L q*floor m (m*bitEntropy q/q))*excess q m w x ≤
      (∑ j,w j*(∑ i,w i*bitEntropy (x j*x i)))-(m/q)^2*bitEntropy (q*q) :=
    (mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left VF
      (div_nonneg Q.1.le (L_pos Q).le)) m) D).trans U
  have CU := FranklV22YZEarlyCountSlopeFinal.actual_B5_raw_count_without_assumptions q m w x Q hM hmq hx hw hw1 hm hfit
  have H := actual_early_hinge_009 q m w x hq hx hw hw1 hm hfit
  have G := mul_le_mul_of_nonneg_left HU histPrice_pos.le
  change (m/q)^2*poolH q q+2*(m/q)*(1-m/q)*poolH q 0-
      (2*(mixedTangent q 0+m*(mixedTangent q 1-mixedTangent q 0))-
        mixedC q*floor m (m*bitEntropy q/q))*excess q m w x
      ≤ _ at CU
  change 0.045*(1-m/q)-(0.50*hingeSharp 0.09 q)*excess q m w x ≤ _ at H
  unfold fitted transfer literalEarlyLaw
  linear_combination G + CU + H

theorem actual_early_law_from_paid_scalar {ι : Type*} [Fintype ι]
    (q m : ℝ) (w x : ι→ℝ) (hq : q∈Ioo (0.09:ℝ) 1) (hM : m∈Ioo (0:ℝ) 1) (hmq : m≤q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (hfit : (∑ i,w i*bitEntropy (x i))=m*bitEntropy q/q)
    (hpaid : 0<fitted q m+min 0 (transfer q m)*max 0 (m*(A0 (q*m)-A0 (q*q)))) :
    0<literalEarlyLaw q m w x := by
  have Q : q∈Ioo (0:ℝ) 1 := ⟨by linarith [hq.1],hq.2⟩
  have ⟨D0,D1⟩ := actual_law_contrast_bounds q m w x Q hx hw hw1 hm hfit
  change 0≤excess q m w x at D0
  change excess q m w x≤m*(A0 (q*m)-A0 (q*q)) at D1
  have D1' := D1.trans (le_max_right 0 _)
  have L := mul_le_mul_of_nonpos_left D1' (min_le_left 0 (transfer q m))
  have L' := mul_le_mul_of_nonneg_right (min_le_right 0 (transfer q m)) D0
  exact hpaid.trans_le ((add_le_add_left (L.trans L') _).trans
    (actual_early_law_transport q m w x hq hM hmq hx hw hw1 hm hfit))


noncomputable def paperEarlyDelta (m e u coarse infoα infog : ℝ) : ℝ :=
  sourceT*(u-e-referenceDiff+sourceΓ*(rank m-rank sourceS))+
    (1-2*sourceA)*(bitEntropy m-e)+sourceν*(u-e-referenceDiff)+
    (coarse-bitEntropy m)-(poolH sourceS sourceS-bitEntropy sourceS)+
    sourceA*(bitEntropy (m*m)-u)+sourceA*infoα+histPrice*infog

theorem sourceA_nonneg : 0≤sourceA := by
  unfold sourceA
  rw [bitEntropy_eq_bin,bitEntropy_eq_bin]
  exact div_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (binEntropy_nonneg (by norm_num) (by norm_num)))
    (mul_nonneg (by norm_num) (binEntropy_nonneg (by norm_num) (by norm_num))))
    (log_nonneg (by norm_num))

theorem actual_earlyLaw_le_paper_early_bracket {ι : Type*} [Fintype ι]
    (q m : ℝ) (w x : ι→ℝ) (coarse infoα infog BR : ℝ)
    (hfine : (∑ j,w j*(∑ i,w i*poolH (x i) (x j)))≤coarse)
    (hα : 0 ≤ infoα) (hg : 0 ≤ infog) (hBR : 0≤BR) :
    literalEarlyLaw q m w x ≤
      paperEarlyDelta m (m*bitEntropy q/q) (∑ j,w j*(∑ i,w i*bitEntropy (x j*x i))) coarse infoα infog+
        0.01746*(bitEntropy m-m*bitEntropy q/q)+
        (∑ i,w i*(0.50*max 0 (0.09-x i)))+0.000072+BR := by
  have a := mul_nonneg sourceA_nonneg hα
  have g := mul_nonneg histPrice_pos.le hg
  unfold literalEarlyLaw common paperEarlyDelta histPrice at *
  linear_combination a + g + hBR + hfine

open FranklV22YZEarlyCountSlope (kernel)

theorem count_kernel_in_unit {a x y : ℝ} (ha : a∈Icc (0:ℝ) (1/2))
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    kernel a x y∈Icc (0:ℝ) 1 := by
  unfold kernel
  have A0 : 0≤1-2*a := by linarith [ha.2]
  have P : x*y≤1 := (mul_le_of_le_one_right hx.1 hy.2).trans hx.2
  constructor
  · exact add_nonneg (mul_nonneg ha.1 (add_nonneg hx.1 hy.1))
      (mul_nonneg (mul_nonneg A0 hx.1) hy.1)
  · rw [mul_assoc]
    linarith [mul_le_mul_of_nonneg_left (add_le_add hx.2 hy.2) ha.1,mul_le_mul_of_nonneg_left P A0]

theorem actual_pooled_coarse_Jensen {ι J : Type*} [Fintype ι] [Fintype J]
    (w x : ι→ℝ) (v : J→ℝ) (cell : J→ι→ι→ℝ)
    (hx : ∀ i, x i∈Icc (0:ℝ) 1)
    (hv : ∀ j, 0≤v j) (hcell : ∀ j i k,0≤cell j i k)
    (hcell1 : ∀ j, ∑ k,∑ i,cell j i k=1)
    (hprod : ∀ i k,∑ j,v j*cell j i k=w i*w k) :
    let H (a : ℝ) := ∑ j, v j*binEntropy (∑ k,∑ i,cell j i k*kernel a (x i) (x k))
    (∑ k,w k*(∑ i,w i*poolH (x i) (x k))) ≤ 0.03*H (1/4)+0.97*H (1/8) := by
  dsimp
  have single (a : ℝ) (ha : a∈Icc (0:ℝ) (1/2)) :
      (∑ k,w k*(∑ i,w i*binEntropy (kernel a (x i) (x k)))) ≤
        (∑ j,v j*binEntropy (∑ k,∑ i,cell j i k*kernel a (x i) (x k))) := by
    have each (j : J) : (∑ k,∑ i,cell j i k*binEntropy (kernel a (x i) (x k))) ≤
        binEntropy (∑ k,∑ i,cell j i k*kernel a (x i) (x k)) := by
      let p : ι×ι→ℝ := fun b=>kernel a (x b.2) (x b.1)
      let u : ι×ι→ℝ := fun b=>cell j b.2 b.1
      have H := strictConcave_binEntropy.concaveOn.le_map_sum (t:=Finset.univ) (w:=u) (p:=p)
        (fun a _=>hcell j a.2 a.1)
        (by rw [Fintype.sum_prod_type]; exact hcell1 j)
        (fun b _=>count_kernel_in_unit ha (hx b.2) (hx b.1))
      simpa [Fintype.sum_prod_type,smul_eq_mul,p,u] using H
    have B := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (each j) (hv j)
    have L : (∑ j,v j*(∑ k,∑ i,cell j i k*binEntropy (kernel a (x i) (x k))))=
        ∑ k,w k*(∑ i,w i*binEntropy (kernel a (x i) (x k))) := by
      simp_rw [Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul,hprod]
      ring
    exact L ▸ B
  have A := single (1/4) (by norm_num)
  have B := single (1/8) (by norm_num)
  have J := add_le_add (mul_le_mul_of_nonneg_left A (by norm_num : (0:ℝ)≤0.03))
    (mul_le_mul_of_nonneg_left B (by norm_num : (0:ℝ)≤0.97))
  unfold poolH
  simp_rw [mul_add,Finset.sum_add_distrib]
  convert J using 1
  simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply congrArg₂ (·+·)
  all_goals
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro i hi
    ring

end FranklV22YZEarlyRawTransfer
#print axioms FranklV22YZEarlyRawTransfer.actual_pooled_coarse_Jensen
#print axioms FranklV22YZEarlyRawTransfer.actual_early_law_from_paid_scalar
