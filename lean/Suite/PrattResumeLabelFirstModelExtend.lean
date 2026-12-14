import Suite.PrattResumeLabelPrimeLogWindow
import Suite.PrattResumeLabelMarkedLawSource

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_prime_log_interval (S : Finset ℕ) (a b : ℝ)
    (ha : 1≤a) (hab : a≤b)
    (hS : ∀ q∈S,q.Prime ∧ a<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤b) :
    (∑ q∈S,prattLabelPrimeLogWeight q)≤b-a+2*prattLabelMertensError := by
  let P (t : ℝ) := (Finset.Icc 1 ⌊Real.exp t⌋₊).filter Nat.Prime
  have hMem (q : ℕ) (hq : q.Prime) (t : ℝ) : q∈P t ↔ Real.log (q:ℝ)≤t := by
    have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
    simp only [P,Finset.mem_filter,Finset.mem_Icc,hq,and_true,show 1≤q from hq.pos,
      true_and,Nat.le_floor_iff (Real.exp_pos _).le]
    exact ⟨fun H=>Real.exp_le_exp.mp ((Real.exp_log hq₀).le.trans H),
      fun H=>(Real.exp_log hq₀).symm.le.trans (Real.exp_le_exp.mpr H)⟩
  have hAB : P a⊆P b := fun q hq=>by
    have hp := (Finset.mem_filter.mp hq).2
    exact (hMem q hp b).mpr (((hMem q hp a).mp hq).trans hab)
  have hSS : S⊆P b\P a := by
    intro q hq
    obtain ⟨hp,hl,hu⟩ := hS q hq
    exact Finset.mem_sdiff.mpr ⟨(hMem q hp b).mpr hu,fun H=>not_le_of_gt hl ((hMem q hp a).mp H)⟩
  have H := Finset.sum_le_sum_of_subset_of_nonneg hSS
    (fun q hq _=>pratt_label_prime_log_weight_nonneg q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2)
  have HW := Finset.sum_sdiff (f:=prattLabelPrimeLogWeight) hAB
  have hlo := (abs_le.mp (pratt_label_mertens_real_profile a ha)).1
  have hhi := (abs_le.mp (pratt_label_mertens_real_profile b (ha.trans hab))).2
  change (∑ q∈P a,prattLabelPrimeLogWeight q)-a≥-prattLabelMertensError at hlo
  change (∑ q∈P b,prattLabelPrimeLogWeight q)-b≤prattLabelMertensError at hhi
  linarith only [H,HW,hlo,hhi]

def prattLabelPrimeChildModel (N : ℕ) (f : ℕ→ℝ) : ℝ :=
  ∑ q∈(Finset.Icc 1 N).filter Nat.Prime,f q/((q:ℝ)-1)

theorem pratt_label_first_model_extend (X N : ℕ) (hXN : X≤N) (hU : 4≤Real.log (X:ℝ))
    (f : ℕ→ℝ) (hf : ∀ q,q.Prime → |f q|≤Real.log (q:ℝ)) :
    |prattLabelPrimeChildModel N f-
      (∑ q∈(prattLabelSourceCutoff X).filter Nat.Prime,f q/((q:ℝ)-1))|≤
      2*(Real.log (N:ℝ)-Real.log (X:ℝ)+Real.sqrt (Real.log (X:ℝ))+2*prattLabelMertensError) := by
  let U := Real.log (X:ℝ)
  let V := Real.log (N:ℝ)
  let s := Real.sqrt U
  let a := U-s
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let R := (prattLabelSourceCutoff X).filter Nat.Prime
  have hX : 0<X := by
    by_contra H
    have HH : X=0 := by omega
    rw [HH,Nat.cast_zero,Real.log_zero] at hU
    norm_num at hU
  have hXp : 0<(X:ℝ) := by exact_mod_cast hX
  have hNp : 0<(N:ℝ) := hXp.trans_le (by exact_mod_cast hXN)
  have hUV : U≤V := Real.log_le_log hXp (by exact_mod_cast hXN)
  change 4≤U at hU
  have hUp : 0<U := by linarith
  have hs₀ : 0≤s := Real.sqrt_nonneg _
  have hSq : s^2=U := Real.sq_sqrt hUp.le
  have hS : 2≤s := by
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] using
      Real.sqrt_le_sqrt (show (2:ℝ)^2≤U by linarith)
  have hA : 1≤a := by
    unfold a
    nlinarith only [hSq,hS,mul_nonneg (show 0≤s-2 by linarith) (show 0≤s by linarith)]
  have hAV : a≤V := by unfold a; linarith
  have hD : (X:ℝ)*Real.exp (-s)=Real.exp a := by
    unfold a
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hXp]
  have hRP : R⊆P := by
    intro q hq
    obtain ⟨hd,hp⟩ := Finset.mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hd
    have HR : (q:ℝ)≤(X:ℝ)*Real.exp (-s) := (Nat.le_floor_iff (by positivity)).mp h₂
    have HE : Real.exp (-s)≤1 := Real.exp_le_one_iff.mpr (by linarith)
    have HH : (q:ℝ)≤N := HR.trans (((mul_le_mul_of_nonneg_left HE hXp.le).trans_eq
      (mul_one _)).trans (by exact_mod_cast hXN))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,by exact_mod_cast HH⟩,hp⟩
  have hWin (q : ℕ) (hq : q∈P\R) : q.Prime ∧ a<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤V := by
    obtain ⟨hqP,hqR⟩:=Finset.mem_sdiff.mp hq
    obtain ⟨hqP,hp⟩:=Finset.mem_filter.mp hqP
    have hq0 : (0:ℝ)<q := by exact_mod_cast hp.pos
    have hqD : Real.exp a<(q:ℝ) := by
      apply lt_of_not_ge
      intro h
      rw [←hD] at h
      exact hqR (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,Nat.le_floor h⟩,hp⟩)
    exact ⟨hp,(Real.log_exp a).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hqD),
      Real.log_le_log hq0 (by exact_mod_cast (Finset.mem_Icc.mp hqP).2)⟩
  let G (q : ℕ) := f q/((q:ℝ)-1)
  have HS := Finset.sum_sdiff (f:=G) hRP
  have hEq : prattLabelPrimeChildModel N f-
      (∑ q∈(prattLabelSourceCutoff X).filter Nat.Prime,f q/((q:ℝ)-1))=∑ q∈P\R,G q := by
    change (∑ q∈P,G q)-(∑ q∈R,G q)=_
    linarith only [HS]
  rw [hEq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun q=>2*prattLabelPrimeLogWeight q) (fun q hq=>?_)).trans ?_)
  · have hp := (hWin q hq).1
    have hq₂ : (2:ℝ)≤q := by exact_mod_cast hp.two_le
    have hq₁ : (0:ℝ)<(q:ℝ)-1 := by linarith
    have hlog := Real.log_nonneg (show (1:ℝ)≤q by linarith)
    unfold G prattLabelPrimeLogWeight
    rw [abs_div,abs_of_pos hq₁]
    refine (div_le_div_of_nonneg_right (hf q hp) hq₁.le).trans ?_
    change Real.log (q:ℝ)/((q:ℝ)-1)≤2*(Real.log (q:ℝ)/(q:ℝ))
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hq₁ (by linarith : (0:ℝ)<q)).mpr
    nlinarith only [mul_nonneg hlog (show 0≤(q:ℝ)-2 by linarith)]
  · rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pratt_label_prime_log_interval (P\R) a V hA hAV hWin)
      (by norm_num) |>.trans_eq (by unfold a; ring)

#print axioms pratt_label_first_model_extend
end
end Pratt
