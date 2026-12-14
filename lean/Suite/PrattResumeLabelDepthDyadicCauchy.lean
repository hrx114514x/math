import Suite.PrattResumeLabelDepthNearSecondMoment
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1400000

theorem pratt_label_depth_dyadic_cauchy {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : ℝ→E) (U K ε : ℝ) (hU : 0<U) (hK : 0≤K) (hε : 0<ε)
    (h : ∀ u v : ℝ,U≤u→u≤v→v≤2*u→‖F v-F u‖≤K*u^(-ε)) :
    ∃ β : E,Tendsto F atTop (𝓝 β) := by
  let x (n : ℕ) := U*2^n
  let r := (2:ℝ)^(-ε)
  let C := K*U^(-ε)
  have hC : 0≤C := by unfold C; positivity
  have hr : 0<r := by unfold r; positivity
  have hr' : r<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hx (n : ℕ) : U≤x n := by
    simpa only [mul_one,x] using mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n)) hU.le
  have hx₀ (n : ℕ) : 0<x n := hU.trans_le (hx n)
  have hx' (n : ℕ) : x (n+1)=2*x n := by unfold x; rw [pow_succ]; ring
  have hGeo (n : ℕ) : K*(x n)^(-ε)=C*r^n := by
    unfold x C r
    rw [Real.mul_rpow hU.le (by positivity),←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
      ←Real.rpow_natCast ((2:ℝ)^(-ε)) n,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm (n:ℝ) (-ε)]
    ring
  have hStep (n : ℕ) : dist (F (x n)) (F (x (n+1)))≤C*r^n := by
    rw [dist_comm,dist_eq_norm,←hGeo]
    exact h _ _ (hx n) (by rw [hx']; linarith [hx₀ n]) (by rw [hx'])
  have hSum := (summable_geometric_of_lt_one hr.le hr').mul_left C
  obtain ⟨β,hβ⟩:=cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hStep hSum)
  refine ⟨β,Metric.tendsto_atTop.mpr ?_⟩
  intro δ hδ
  have hDecay := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul C
  rw [mul_zero] at hDecay
  obtain ⟨N₁,H₁⟩:=Metric.tendsto_atTop.mp hβ (δ/2) (by positivity)
  obtain ⟨N₂,H₂⟩:=Metric.tendsto_atTop.mp hDecay (δ/2) (by positivity)
  let N := max N₁ N₂
  refine ⟨x N,?_⟩
  intro v hv
  have hv' : 1≤v/U := by rw [le_div_iff₀ hU,one_mul]; exact (hx N).trans hv
  obtain ⟨n,hn,hvN⟩:=exists_nat_pow_near hv' (by norm_num : (1:ℝ)<2)
  have hxv : x n≤v := by have H := (le_div_iff₀ hU).mp hn; simpa [x,mul_comm] using H
  have hvx : v<x (n+1) := by have H := (div_lt_iff₀ hU).mp hvN; simpa [x,mul_comm] using H
  have hnN : N≤n := by
    by_contra! hNn
    have he : n+1≤N := by omega
    have hh : x (n+1)≤x N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) he) hU.le
    linarith
  have hfn := H₁ n ((le_max_left _ _).trans hnN)
  have hDn := H₂ n ((le_max_right _ _).trans hnN)
  have hDn' : C*r^n<δ/2 := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hDn
    exact hDn
  have hF := h (x n) v (hx n) hxv (by rw [←hx']; exact hvx.le)
  rw [hGeo] at hF
  exact (dist_triangle (F v) (F (x n)) β).trans_lt (by rw [dist_eq_norm (F v)]; linarith)

#print axioms pratt_label_depth_dyadic_cauchy
end
end Pratt
