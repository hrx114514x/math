import Suite.PrattResumeLabelCenteredBaseMoment
import Suite.PrattResumeLabelRenewalMass
import Suite.PrattResumeAttachHarmonic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3300000

/-- Exact logarithmically weighted diagonal divisor budget in §4.
It uses unit bands and the true centered-moment prefix, not a prime
number theorem or an assumed denominator bound. -/
theorem pratt_label_centered_diagonal_refined_budget (g : ℕ→ℝ) (c U D β : ℝ)
    (hU : 2≤U) (hD : 0≤D) (hβ : β≤1)
    (hM : ∀ t,0≤t→prattLabelCenteredActualMoment g c t≤D*(1+t)^(1-β))
    (S : Finset ℕ) (hS : ∀ q∈S,q.Prime ∧ 2≤U-Real.log (q:ℝ)) :
    (∑ q∈S,(prattLabelCentered g c q)^2/((q:ℝ)*(U-Real.log (q:ℝ)))) ≤
      Real.exp 1*D*(1+U)^(1-β)*(1+Real.log U) := by
  let Y := prattLabelCentered g c
  let t (q : ℕ) := U-Real.log (q:ℝ)
  let k (q : ℕ) := ⌊t q⌋₊
  let N := ⌊U⌋₊
  let I := Finset.Icc 1 N
  let C := Real.exp 1*D*(1+U)^(1-β)
  have hC : 0≤C := by unfold C; positivity
  have hN : 0<N := by
    change 1≤N
    exact Nat.le_floor (by simpa only [Nat.cast_one] using (show (1:ℝ)≤U by linarith))
  have hMap (q : ℕ) (hq : q∈S) : k q∈I := by
    have hT : 1≤t q := by have H := (hS q hq).2; change 2≤t q at H; linarith
    have hT' : t q≤U := by unfold t; linarith [Real.log_natCast_nonneg q]
    exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa only [Nat.cast_one] using hT),Nat.floor_mono hT'⟩
  change (∑ q∈S,Y q^2/((q:ℝ)*t q))≤C*(1+Real.log U)
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  have hRow (n : ℕ) (hn : n∈I) :
      (∑ q∈S.filter (fun q=>k q=n),Y q^2/((q:ℝ)*t q))≤C/(n:ℝ) := by
    let F := S.filter (fun q=>k q=n)
    let v := U-(n:ℝ)
    have hn₀ : 0<(n:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    by_cases hF : F.Nonempty
    · have H (q : ℕ) (hq : q∈F) : q.Prime ∧ v-1<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤v ∧ (n:ℝ)≤t q := by
        obtain ⟨hqS,hqn⟩:=Finset.mem_filter.mp hq
        have ht₂ := (hS q hqS).2
        change 2≤t q at ht₂
        have hqL : (n:ℝ)≤t q := hqn ▸ Nat.floor_le (by linarith)
        have hqR : t q<(n:ℝ)+1 := hqn ▸ Nat.lt_floor_add_one (t q)
        exact ⟨(hS q hqS).1,by unfold t at hqR; unfold v; linarith,
          by unfold t at hqL; unfold v; linarith,hqL⟩
      have hv : 0≤v := by
        obtain ⟨q,hq⟩:=hF
        exact (Real.log_natCast_nonneg _).trans (H q hq).2.2.1
      have hvU : v≤U := by unfold v; linarith
      let P := prattLabelExpPrimeCut v
      have hSub : F⊆P := by
        intro q hq
        obtain ⟨hQ,_,hL,_⟩:=H q hq
        have hq₀ : 0<(q:ℝ) := by exact_mod_cast hQ.pos
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hQ.pos,Nat.le_floor
          ((Real.exp_log hq₀).symm.le.trans (Real.exp_le_exp.mpr hL))⟩,hQ⟩
      have hSum : (∑ q∈F,Y q^2/(q:ℝ))≤C := by
        calc
          _ ≤ ∑ q∈F,Real.exp (1-v)*Y q^2 := by
            apply Finset.sum_le_sum
            intro q hq
            have hQ : 0<(q:ℝ) := by exact_mod_cast (H q hq).1.pos
            have HH : Real.exp (v-1)≤(q:ℝ) :=
              ((Real.exp_le_exp.mpr (H q hq).2.1.le)).trans_eq (Real.exp_log hQ)
            have H₁ := one_div_le_one_div_of_le (Real.exp_pos _) HH
            rw [one_div,one_div,←Real.exp_neg,show -(v-1)=1-v by ring] at H₁
            exact (mul_le_mul_of_nonneg_right H₁ (sq_nonneg (Y q))).trans_eq' (by ring)
          _ = Real.exp (1-v)*(∑ q∈F,Y q^2) := by rw [Finset.mul_sum]
          _ ≤ Real.exp (1-v)*(∑ q∈P,Y q^2) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>sq_nonneg _)) (Real.exp_pos _).le
          _ = Real.exp 1*prattLabelCenteredActualMoment g c v := by
            change _=Real.exp 1*(Real.exp (-v)*(∑ q∈P,Y q^2))
            rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
          _ ≤ Real.exp 1*(D*(1+U)^(1-β)) := mul_le_mul_of_nonneg_left
            ((hM v hv).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) hD)) (Real.exp_pos _).le
          _ = _ := by unfold C; ring
      calc
        _ = ∑ q∈F,(Y q^2/(q:ℝ))/t q := by
          apply Finset.sum_congr rfl
          intro q _
          rw [div_div]
        _ ≤ ∑ q∈F,(Y q^2/(q:ℝ))/(n:ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          exact div_le_div_of_nonneg_left (by positivity) hn₀ (H q hq).2.2.2
        _ = (∑ q∈F,Y q^2/(q:ℝ))/(n:ℝ) := (Finset.sum_div _ _ _).symm
        _ ≤ _ := div_le_div_of_nonneg_right hSum hn₀.le
    · rw [show S.filter (fun q=>k q=n)=∅ from Finset.not_nonempty_iff_eq_empty.mp hF,Finset.sum_empty]
      positivity
  have hlog : Real.log (N:ℝ)≤Real.log U :=
    Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le (by linarith))
  calc
    _ ≤ ∑ n∈I,C/(n:ℝ) := Finset.sum_le_sum hRow
    _ = C*(∑ n∈I,1/(n:ℝ)) := by simp only [Finset.mul_sum,mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pratt_harmonic_multipliers_le_log I N 1 (by norm_num) (fun n h=>by
        have H := Finset.mem_Icc.mp h
        exact ⟨H.1,H.2⟩)).trans (by rw [one_mul]; linarith)) hC

#print axioms pratt_label_centered_diagonal_refined_budget
end
end Pratt
