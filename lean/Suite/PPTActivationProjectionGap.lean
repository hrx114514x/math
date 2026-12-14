import Suite.PPTActivationOperator
import Mathlib.Tactic.Linarith

open scoped InnerProductSpace BigOperators
namespace PPTActivationProjectionGap
noncomputable section

open PPTActivationOperator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsProjection (Q : Op H) : Prop := Q.adjoint = Q ∧ Q*Q = Q

private theorem projection_energy (Q : Op H) (hQ : IsProjection Q) (x : H) :
    RCLike.re (@inner ℂ _ _ x (Q x)) = ‖Q x‖^2 := by
  have hmul : Q (Q x) = Q x := by
    simpa only [ContinuousLinearMap.mul_apply] using congrArg (fun T : Op H => T x) hQ.2
  have h : @inner ℂ _ _ x (Q x) = @inner ℂ _ _ (Q x) (Q x) := by
    calc
      _ = @inner ℂ _ _ x (Q.adjoint (Q x)) := by rw [hQ.1,hmul]
      _ = _ := ContinuousLinearMap.adjoint_inner_right Q x (Q x)
  rw [h]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

theorem projection_contract (Q : Op H) (hQ : IsProjection Q) (x : H) :
    ‖Q x‖ ≤ ‖x‖ := by
  have h := re_inner_le_norm (𝕜:=ℂ) x (Q x)
  rw [projection_energy Q hQ x,pow_two] at h
  by_cases h0 : Q x = 0
  · simp [h0]
  · exact le_of_mul_le_mul_right h (norm_pos_iff.mpr h0)

theorem projection_fixed_of_equal_norm (Q : Op H) (hQ : IsProjection Q) (x : H)
    (hn : ‖Q x‖ = ‖x‖) : Q x = x := by
  have h := norm_sub_sq (𝕜:=ℂ) x (Q x)
  rw [projection_energy Q hQ x,hn] at h
  have hh : ‖x-Q x‖ = 0 := by nlinarith [norm_nonneg (x-Q x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hh)).symm

theorem word_contract (L : List (Op H)) (hp : ∀ Q ∈ L, IsProjection Q) (x : H) :
    ‖L.prod x‖ ≤ ‖x‖ := by
  induction L with
  | nil => simp
  | cons P L ih =>
    rw [List.prod_cons,ContinuousLinearMap.mul_apply]
    exact (projection_contract P (hp P (List.mem_cons_self ..)) _).trans
      (ih fun Q hQ => hp Q (List.mem_cons_of_mem _ hQ))

theorem word_fixed_of_equal_norm (L : List (Op H)) (hp : ∀ Q ∈ L, IsProjection Q)
    (x : H) (hn : ‖L.prod x‖ = ‖x‖) :
    L.prod x = x ∧ ∀ Q ∈ L, Q x = x := by
  induction L with
  | nil => simp
  | cons P L ih =>
    have hpP := hp P (List.mem_cons_self ..)
    have hpL : ∀ Q ∈ L, IsProjection Q := fun Q hQ => hp Q (List.mem_cons_of_mem _ hQ)
    simp only [List.prod_cons,ContinuousLinearMap.mul_apply] at hn ⊢
    have hL := word_contract L hpL x
    have hP := projection_contract P hpP (L.prod x)
    have he : ‖L.prod x‖ = ‖x‖ := by linarith
    obtain ⟨hf,hfs⟩ := ih hpL he
    rw [hf] at hn ⊢
    have hfP := projection_fixed_of_equal_norm P hpP x hn
    refine ⟨hfP,fun Q hQ => ?_⟩
    rcases List.mem_cons.mp hQ with rfl | hm
    · exact hfP
    · exact hfs Q hm

/-- In a proper complex Hilbert space (in particular, finite-dimensional
Euclidean space), a finite word of orthogonal projections with trivial
common fixed space has operator norm strictly less than one. -/
theorem word_norm_lt_one [ProperSpace H]
    (L : List (Op H)) (hp : ∀ Q ∈ L, IsProjection Q)
    (htrivial : ∀ x : H, (∀ Q ∈ L, Q x = x) → x = 0) :
    ‖L.prod‖ < 1 := by
  let T := L.prod
  have hn : (Metric.closedBall (0 : H) 1).Nonempty := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0 : H) 1).exists_isMaxOn hn
    T.continuous.norm.continuousOn
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have hop : ‖T‖ ≤ ‖T x‖ := by
    apply T.opNorm_le_bound (norm_nonneg _)
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · have hyr : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let c : ℂ := ((‖y‖:ℝ):ℂ)⁻¹
      have hc : ‖c‖ = ‖y‖⁻¹ := by
        simp [c,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y)]
      have hz : c • y ∈ Metric.closedBall (0 : H) 1 := by
        simp [Metric.mem_closedBall,dist_zero_right,norm_smul,hc,inv_mul_cancel₀ hyr.ne']
      have hm := hmax hz
      change ‖T (c • y)‖ ≤ ‖T x‖ at hm
      rw [map_smul,norm_smul,hc] at hm
      have hz' := mul_le_mul_of_nonneg_left hm (norm_nonneg y)
      rwa [← mul_assoc,mul_inv_cancel₀ hyr.ne',one_mul,mul_comm ‖y‖] at hz'
  change ‖T‖ < 1
  by_contra! h
  have hl : ‖T x‖ ≤ ‖x‖ := word_contract L hp x
  have he : ‖L.prod x‖ = ‖x‖ := by change ‖T x‖ = ‖x‖; linarith
  have h0 := htrivial x (word_fixed_of_equal_norm L hp x he).2
  simp [h0] at hop
  rw [hop,norm_zero] at h
  exact (not_le_of_gt zero_lt_one) h

#print axioms word_norm_lt_one
end
end PPTActivationProjectionGap
