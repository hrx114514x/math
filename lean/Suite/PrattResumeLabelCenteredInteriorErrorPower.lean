import Suite.PrattResumeLabelCenteredInteriorError
import Suite.PrattResumeLabelCenteredAbsPrefix
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_label_centered_interior_error_power (B β : ℝ) (hB : 0≤B)
    (hβ : 0≤β) (hβ' : β<1) :
    ∃ K : ℝ,0<K ∧ ∀ X : ℕ,0<X→let U := Real.log (X:ℝ)
      4≤U → ∀ (g : ℕ→ℝ) (c : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→
      (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) →
      let W := prattLabelInteriorSquareWeight X (prattLabelCentered g c)
      (∑ d∈prattLabelSourceCutoff X,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)))≤
        K*U^(1-β/2)*(1+Real.log U) := by
  obtain ⟨A,hA,HA⟩:=pratt_label_centered_abs_prefix B β hB hβ hβ'
  let C := (2/Real.log 2+8)*(3+2*prattLabelMertensError)
  have hC : 0<C := by
    unfold C
    apply mul_pos (by positivity)
    linarith [pratt_label_mertens_error_nonneg]
  have hExp : 0≤1-β/2 := by linarith
  have hBexp : 0≤1-β := by linarith
  refine ⟨Real.exp 1*B*2^(1-β/2)+C*A*3^(1-β/2),by positivity,?_⟩
  intro X hX U hU g c hg hc hM
  let Y := prattLabelCentered g c
  let P := prattLabelInteriorBasePrimes X
  let v := Real.log (2*(X:ℝ))
  have hX₀ : 0<(X:ℝ) := by exact_mod_cast hX
  have hU₀ : 0<U := by linarith
  have hv : 0≤v := Real.log_nonneg (by exact_mod_cast (show 1≤2*X by omega))
  have hL : 0≤1+Real.log U := by linarith [Real.log_nonneg (show 1≤U by linarith)]
  have hV : 1+v≤3*U := by
    change 1+Real.log (2*(X:ℝ))≤3*U
    rw [Real.log_mul (by norm_num) hX₀.ne']
    change 1+(Real.log (2:ℝ)+U)≤3*U
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hDiag : (1+U)^(1-β)≤2^(1-β/2)*U^(1-β/2) := by
    calc
      _ ≤ (1+U)^(1-β/2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2*U)^(1-β/2) := Real.rpow_le_rpow (by positivity) (by linarith) hExp
      _ = _ := Real.mul_rpow (by norm_num) hU₀.le
  have hS : (∑ q∈P, |Y q|/(q:ℝ))≤ A*(3^(1-β/2)*U^(1-β/2)) := by
    calc
      _ ≤ ∑ q∈P,|Y q|/((q:ℝ)-1) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq₂ : (2:ℝ)≤q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) (by linarith)
      _ ≤ A*(1+v)^(1-β/2) := by
        change (∑ q∈prattLabelInteriorBasePrimes X,|Y q|/((q:ℝ)-1))≤_
        rw [pratt_label_interior_base_is_prefix X hX]
        exact HA g c hg hc hM v hv
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hA.le
        rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤3) hU₀.le]
        exact Real.rpow_le_rpow (by positivity) hV hExp
  refine (pratt_label_centered_interior_error X g c B β hg hc hU hB hβ'.le hM).trans ?_
  change Real.exp 1*B*(1+U)^(1-β)*(1+Real.log U)+C*(1+Real.log U)*
      (∑ q∈P, |Y q|/(q:ℝ))≤_
  calc
    _ ≤ Real.exp 1*B*(2^(1-β/2)*U^(1-β/2))*(1+Real.log U)+
          C*(1+Real.log U)*(A*(3^(1-β/2)*U^(1-β/2))) :=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDiag (by positivity)) hL)
        (mul_le_mul_of_nonneg_left hS (mul_nonneg hC.le hL))
    _ = _ := by ring

#print axioms pratt_label_centered_interior_error_power
end
end Pratt
