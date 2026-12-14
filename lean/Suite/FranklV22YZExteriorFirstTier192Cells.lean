import Suite.FranklV22YZExteriorFirstTier192

namespace FranklV22YZExteriorFirstTier192
open Real Set Finset FranklV22YZClosedRateCell FranklV22YZAdaptiveSecondTier
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZExteriorGram
open FranklV22ShiftRatLog FranklV22ShiftRatEntropy
open FranklV22YZE2SimpleDebit (intervalCheck intervalCheck_sound)
open FranklV22YZActualExteriorDebit FranklV22YZS12GateOptimizer FranklV22YZActualSecondPlane
open scoped BigOperators
def fCap192 : ℚ := 2.2821773231

private theorem fs_factor_cap : (1/sqrt (0.192:ℝ))≤(fCap192:ℝ) := by
  apply (div_le_iff₀ (sqrt_pos.2 (by norm_num))).2
  have T : (1/(fCap192:ℝ))≤sqrt 0.192 :=
    (le_sqrt (by norm_num [fCap192]) (by norm_num)).2 (by norm_num [fCap192])
  exact (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num [fCap192] : (0:ℝ)<(fCap192:ℝ))).1 T)

def certLo192 (l r : ℚ) : Bool :=
  let X := makeCell l r
  let F := fCap192*(r*X.nhi)
  decide (X.Valid ∧ F≤1.110*X.glo ∧ F≤X.glo+0.18*(hlo l r-(0.09/0.6112)*r)
    ∧ 6.6*F+0.35*r≤7.6*X.glo)
def certHi192 (l r : ℚ) : Bool :=
  let X := makeCell l r
  decide (X.Valid ∧ fCap192*(r*X.nhi)≤0.707*X.glo)

private theorem site_box_bound (l r : ℚ) (x : ℝ) (H : (makeCell l r).Valid)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) :
    fs x≤((fCap192*(r*(makeCell l r).nhi):ℚ):ℝ) ∧
    ((makeCell l r).glo:ℝ)≤g x ∧ (hlo l r:ℝ)≤h x := by
  have A := actual_cell_enclosure (makeCell l r) H x hx.1 hx.2
  have F0 : 0≤f x := by rw [f_eq]; exact sqrt_nonneg _
  constructor
  · have Q := mul_le_mul fs_factor_cap A.2.1.2 F0 (by norm_num [fCap192] : (0:ℝ)≤(fCap192:ℝ))
    push_cast at Q ⊢
    exact Q
  · exact ⟨A.2.2.1.1,A.1.1⟩
theorem certLo192_sound (l r : ℚ) (C : certLo192 l r=true) (x : ℝ)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) :
    fs x-g x≤0.110*g x ∧ fs x-g x≤0.18*(h x-(0.09/0.6112)*x) ∧
      0.35*x+6.6*(fs x-g x)≤g x := by
  obtain ⟨H,A,B,D⟩ := of_decide_eq_true C
  obtain ⟨F,G,J⟩ := site_box_bound l r x H hx
  have X : ((fCap192*(r*(makeCell l r).nhi):ℚ):ℝ)≤((1.110*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr A
  have Y : ((fCap192*(r*(makeCell l r).nhi):ℚ):ℝ)≤
      (((makeCell l r).glo+0.18*(hlo l r-(0.09/0.6112)*r):ℚ):ℝ) := Rat.cast_le.mpr B
  have Z : ((6.6*(fCap192*(r*(makeCell l r).nhi))+0.35*r:ℚ):ℝ)≤
      ((7.6*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr D
  push_cast at F X Y Z
  norm_num [div_eq_mul_inv] at Y ⊢
  exact ⟨by linarith only [F,G,X],by linarith only [F,G,J,Y,hx.2],by linarith only [F,G,Z,hx.2]⟩

theorem certHi192_sound (l r : ℚ) (C : certHi192 l r=true) (x : ℝ)
    (hx : x∈Icc (l:ℝ) (r:ℝ)) : fs x≤0.707*g x := by
  obtain ⟨H,A⟩ := of_decide_eq_true C
  obtain ⟨F,G,J⟩ := site_box_bound l r x H hx
  have X : ((fCap192*(r*(makeCell l r).nhi):ℚ):ℝ)≤((0.707*(makeCell l r).glo:ℚ):ℝ) := Rat.cast_le.mpr A
  push_cast at F X
  linarith only [F,G,X]


open FranklV22ShiftRatLog FranklV22ShiftRatEntropy
open FranklV22YZAffineDiagonalTail
private theorem log20_lower : (2.75:ℝ)≤log 20 := by
  have A := (directed_log 20 (by norm_num) (by decide +kernel)).1
  have B : (((2.75:ℚ):ℝ))≤(lower 20:ℝ) :=
    Rat.cast_le.mpr (by decide +kernel : (2.75:ℚ)≤lower 20)
  norm_num at A B ⊢
  exact B.trans A

theorem first192_low_tail (x : ℝ) (hx : x∈Icc (0:ℝ) 0.05) :
    fs x-g x≤0.110*g x ∧ fs x-g x≤0.18*(h x-(0.09/0.6112)*x) ∧
      0.35*x+6.6*(fs x-g x)≤g x := by
  rcases eq_or_lt_of_le hx.1 with E|X
  · rw [←E]
    norm_num [fs,g,f_eq,D,h]
  have x1 : x≤1 := hx.2.trans (by norm_num)
  have Xsq : x^2≤0.0025 := by
    have T := pow_le_pow_left₀ X.le hx.2 2
    norm_num at T ⊢
    exact T
  have A : (5.5:ℝ)≤-log 0.0025 := by
    rw [show (0.0025:ℝ)=(20^2)⁻¹ by norm_num,log_inv,log_pow,neg_neg]
    linarith only [log20_lower]
  have B : (2.75:ℝ)≤-log 0.05 := by
    rw [show (0.05:ℝ)=(20:ℝ)⁻¹ by norm_num,log_inv,neg_neg]
    exact log20_lower
  have L := h_lower_small 5.5 0.0025 (x^2) (sq_pos_of_pos X) Xsq (by norm_num) A
  have H := h_lower_small 2.75 0.05 x X hx.2 (by norm_num) B
  have G : (1/sqrt (0.192:ℝ))*x≤g x := by
    unfold g
    apply le_sqrt_of_sq_le
    rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ)≤0.192),one_pow]
    nlinarith only [L,sq_nonneg x]
  have F : f x≤x := by
    rw [f_eq]
    exact (sqrt_le_sqrt (D_le_sq x X x1)).trans_eq (sqrt_sq X.le)
  have r0 : 0≤1/sqrt (0.192:ℝ) := by positivity
  have FD := (mul_le_mul_of_nonneg_left F r0).trans G
  change fs x≤g x at FD
  have C : x≤g x := by
    unfold g
    apply le_sqrt_of_sq_le
    linarith only [L,sq_nonneg x]
  have Gn : 0≤g x := sqrt_nonneg _
  have Z : (0.09/0.6112:ℝ)*x≤h x := by
    have T : (0.09/0.6112:ℝ)≤2.75 := by norm_num
    exact (mul_le_mul_of_nonneg_right T X.le).trans H
  exact ⟨by linarith only [FD,Gn],by linarith only [FD,Z],by linarith only [FD,C,X.le]⟩

theorem first192_high_tail (x : ℝ) (hx : x∈Icc (0.9999:ℝ) 1) : fs x≤0.707*g x := by
  have D := diag_very_high x hx
  have T : f x≤sqrt (7/80:ℝ)*g x := by
    rw [f_eq]
    unfold g
    rw [←sqrt_mul (by norm_num : (0:ℝ)≤7/80),pow_two]
    exact sqrt_le_sqrt D
  have N : (1/sqrt (0.192:ℝ))*sqrt (7/80)≤0.707 := by
    rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ (sqrt_pos.2 (by norm_num))).2
    rw [show (0.707:ℝ)*sqrt 0.192=sqrt ((0.707:ℝ)^2*0.192) by
      rw [sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ)≤0.707)]]
    exact sqrt_le_sqrt (by norm_num)
  unfold fs
  have Q := mul_le_mul_of_nonneg_left T (by positivity : 0≤1/sqrt (0.192:ℝ))
  rw [←mul_assoc] at Q
  exact Q.trans (mul_le_mul_of_nonneg_right N (sqrt_nonneg _))



theorem actual_first_tier_debit_of_closed_cells {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (nL nH : ℕ) (CL : intervalCheck certLo192 nL 0.05 0.999=true)
    (CH : intervalCheck certHi192 nH 0.999 0.9999=true)
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.6112≤WAvg w x)
    (he : WAvg w (fun i=>h (x i))≤0.09) :
    debit w x≤0.192*actualWeightedOptimizer w x tr := by
  apply actual_first_tier_debit_of_pointwise w x tr hw hW hx hm he
  · intro y hy Hy
    by_cases L : y≤0.05
    · exact first192_low_tail y ⟨hy.1,L⟩
    · exact intervalCheck_sound certLo192 _ certLo192_sound nL 0.05 0.999 CL y
        (by push_cast; exact ⟨(le_of_not_ge L),Hy.le⟩)
  · intro y hy Hy
    by_cases H : y≤0.9999
    · exact intervalCheck_sound certHi192 _ certHi192_sound nH 0.999 0.9999 CH y
        (by push_cast; exact ⟨Hy,H⟩)
    · exact first192_high_tail y ⟨le_of_not_ge H,hy.2⟩
end FranklV22YZExteriorFirstTier192
#print axioms FranklV22YZExteriorFirstTier192.actual_first_tier_debit_of_closed_cells
