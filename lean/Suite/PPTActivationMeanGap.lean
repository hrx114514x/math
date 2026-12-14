import Suite.PPTActivationProjectionGap

namespace PPTActivationProjectionGap
open PPTActivationOperator
open scoped InnerProductSpace BigOperators
noncomputable section

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [ProperSpace H] [Fintype I] [Nonempty I]

/-- The actual uniform mean of any nonempty finite family with
trivial common fixed space is a strict contraction. This is the
source's first-stage strict local gap, expressed in operator norm. -/
theorem uniform_projection_mean_norm_lt_one (Q : I→Op H)
    (hQ : ∀ i,IsProjection (Q i))
    (triv : ∀ x : H,(∀ i,Q i x=x)→x=0) :
    ‖((Fintype.card I:ℝ)⁻¹:ℂ)•∑ i,Q i‖<1 := by
  classical
  let c : ℝ := Fintype.card I
  have c0 : 0<c := by dsimp [c]; exact_mod_cast Fintype.card_pos (α:=I)
  let M : Op H := (c:ℂ)⁻¹•∑ i,Q i
  change ‖M‖<1
  have hnonempty : (Metric.closedBall (0:H) 1).Nonempty := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0:H) 1).exists_isMaxOn hnonempty
    M.continuous.norm.continuousOn
  have hx1 : ‖x‖≤1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have op : ‖M‖≤‖M x‖ := by
    apply M.opNorm_le_bound (norm_nonneg _)
    intro y
    by_cases hy : y=0
    · simp [hy]
    · have yp : 0<‖y‖ := norm_pos_iff.mpr hy
      let β : ℂ := ((‖y‖:ℝ):ℂ)⁻¹
      have βnorm : ‖β‖=‖y‖⁻¹ := by
        simp [β,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y)]
      have z : β•y∈Metric.closedBall (0:H) 1 := by
        simp [Metric.mem_closedBall,dist_zero_right,norm_smul,βnorm,inv_mul_cancel₀ yp.ne']
      have h := hmax z
      change ‖M (β•y)‖≤‖M x‖ at h
      rw [map_smul,norm_smul,βnorm] at h
      have Z := mul_le_mul_of_nonneg_left h (norm_nonneg y)
      rwa [←mul_assoc,mul_inv_cancel₀ yp.ne',one_mul,mul_comm ‖y‖] at Z
  by_cases x0 : x=0
  · exact op.trans_lt (by simp [x0])
  have nf : ∃ i,Q i x≠x := by
    by_contra! h
    exact x0 (triv x h)
  obtain ⟨i,ni⟩:=nf
  have ctr (j : I) := projection_contract (Q j) (hQ j) x
  have lt : ‖Q i x‖<‖x‖ :=
    (ctr i).lt_of_ne (fun e=>ni (projection_fixed_of_equal_norm _ (hQ i) _ e))
  have total : (∑ j,‖Q j x‖)<c*‖x‖ := by
    have h : (∑ j,‖Q j x‖)<∑ _j : I,‖x‖ :=
      Finset.sum_lt_sum (fun j _=>ctr j) ⟨i,Finset.mem_univ i,lt⟩
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,c] using h
  have mx : ‖M x‖<‖x‖ := by
    have cNorm : ‖(c:ℂ)⁻¹‖=c⁻¹ := by
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg c0.le]
    calc
      _=c⁻¹*‖∑ j,Q j x‖ := by
        simp only [M,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,norm_smul,cNorm]
      _≤c⁻¹*(∑ j,‖Q j x‖) := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr c0.le)
      _<c⁻¹*(c*‖x‖) := mul_lt_mul_of_pos_left total (inv_pos.mpr c0)
      _=‖x‖ := by rw [←mul_assoc,inv_mul_cancel₀ c0.ne',one_mul]
  exact op.trans_lt (mx.trans_le hx1)

#print axioms uniform_projection_mean_norm_lt_one
end
end PPTActivationProjectionGap
