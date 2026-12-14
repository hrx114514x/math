import Suite.PrattResumeLabelBoundarySmallMultipliers
import Suite.PrattResumeLabelActualBoundaryDiagonal
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_label_generic_boundary_diagonal (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ X : ℕ,256≤Real.log (X:ℝ) →
      ∀ Y : ℕ→ℝ,(∀ q,q.Prime→|Y q|≤B*Real.log (q:ℝ)) →
      (∑ z∈prattLabelActualBoundaryPairs X,Y z.2^2)≤K*(X:ℝ)*Real.sqrt (Real.log (X:ℝ)) := by
  obtain ⟨A,hA,HA⟩:=pratt_label_boundary_small_multiplier_budget
  refine ⟨4*B^2*(2*A+4),by positivity,?_⟩
  intro X hU Y hY
  let U := Real.log (X:ℝ)
  let L := prattLabelLargeMultiplierCut X
  let R := Real.sqrt U
  let C := 4*B^2*U^2
  obtain ⟨hX,hL,_,hLog,hCut,_⟩:=pratt_label_large_multiplier_scale X hU
  have hX₀ : 0<(X:ℝ) := by exact_mod_cast hX
  have hU₀ : 0<U := by change 256≤U at hU; linarith
  have hR₀ : 0<R := Real.sqrt_pos.mpr hU₀
  have hR₁ : 2≤R := by
    unfold R
    rw [Real.le_sqrt (by norm_num) hU₀.le]
    change 256≤U at hU
    norm_num
    linarith
  have hR₂ : R^2=U := Real.sq_sqrt hU₀.le
  have hVal : ∀ z∈prattLabelActualBoundaryPairs X,z.1.Prime ∧ X<z.1 ∧ z.1≤2*X ∧ z.2.Prime ∧
          z.2≤2*X ∧ z.2∣z.1-1 ∧ (z.1-1)/z.2≤L ∧ Y z.2^2≤C := by
    intro z hz
    obtain ⟨H,hD,hCut⟩:=Finset.mem_filter.mp hz
    obtain ⟨hP,hQ⟩:=Finset.mem_product.mp H
    obtain ⟨hPI,hPP⟩:=Finset.mem_filter.mp hP
    obtain ⟨hQI,hQP⟩:=Finset.mem_filter.mp hQ
    obtain ⟨hpL,hpU⟩:=Finset.mem_Icc.mp hPI
    have hqU := (Finset.mem_Icc.mp hQI).2
    have hm : (z.1-1)/z.2≤L := by
      let m := (z.1-1)/z.2
      have hm : 0<m := by
        have hh : m*z.2=z.1-1 := Nat.div_mul_cancel hD
        have hp₂ := hPP.two_le
        by_contra! hn
        have hm0 : m=0 := Nat.eq_zero_of_le_zero hn
        rw [hm0,zero_mul] at hh
        exact (Nat.sub_pos_of_lt hPP.one_lt).ne' hh.symm
      have he : z.2*m+1=z.1 := by
        rw [Nat.mul_comm,Nat.div_mul_cancel hD,Nat.sub_add_cancel hPP.one_lt.le]
      exact pratt_label_actual_large_multiplier X z.2 m hQP hCut hm (he ▸ hpU)
    have hqLog : Real.log (z.2:ℝ)≤2*U := by
      have hh := Real.log_le_log (by exact_mod_cast hQP.pos) (by exact_mod_cast hqU : (z.2:ℝ)≤(2:ℝ)*X)
      rw [Real.log_mul (by norm_num) hX₀.ne'] at hh
      change Real.log (z.2:ℝ)≤Real.log (2:ℝ)+U at hh
      change 256≤U at hU
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hSq : Y z.2^2≤C := by
      have hh := (hY _ hQP).trans (mul_le_mul_of_nonneg_left hqLog hB.le)
      have hj := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at hj
      exact hj.trans_eq (by unfold C; ring)
    exact ⟨hPP,by omega,hpU,hQP,hqU,hD,hm,hSq⟩
  have H := HA X L hU hL le_rfl (prattLabelActualBoundaryPairs X) (fun q=>Y q^2) C
    (by positivity) (fun q=>sq_nonneg _) hVal
  have hOne : 1+Real.log (L:ℝ)≤2*R := by change Real.log (L:ℝ)≤1+R at hLog; linarith
  have hh : (L:ℝ)≤2*(X:ℝ)/(U*R) := hCut
  refine H.trans ?_
  calc
    _ ≤ C*(A*(X:ℝ)/U^2*(2*R)+2*(2*(X:ℝ)/(U*R))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hOne (by positivity))
        (mul_le_mul_of_nonneg_left hh (by norm_num))) (by positivity)
    _ = _ := by
      unfold C
      field_simp [hU₀.ne',hR₀.ne']
      rw [←hR₂]
      ring

#print axioms pratt_label_generic_boundary_diagonal
end
end Pratt
