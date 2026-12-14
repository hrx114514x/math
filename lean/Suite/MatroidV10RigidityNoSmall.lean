import Suite.MatroidV10RigidityLoads

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq E] [DecidableEq C]

/-- The original slot identity yields a simpler stronger consequence than
    the O(1) small-label statement: a group this close to optimal has no
    small positive merged line at all. -/
theorem close_plane_lines_all_large
    (edge : E → Finset V) (w : E → ℝ) (slack : V → ℝ)
    (d Δ : ℝ) (hd : 0 < d) (hΔ : Δ < 1/(2*(d+1)))
    (hCount : ∀ e, ((edge e).card : ℝ)=d+1)
    (hCap : ∀ v, slack v ≤ Δ)
    (hId : ∀ e, 1-d*w e = (∑ v ∈ edge e,slack v)-Δ) :
    ∀ e, 1/(2*(d+1)) < w e := by
  classical
  intro e
  have hS : (∑ v ∈ edge e,slack v) ≤ (d+1)*Δ := by
    have h := Finset.sum_le_sum (s := edge e) (fun v _ => hCap v)
    simpa only [Finset.sum_const,nsmul_eq_mul,hCount e] using h
  have hLow : 1/d-Δ ≤ w e := by
    have hD : d * (1/d) = 1 := by field_simp
    apply le_of_mul_le_mul_left _ hd
    rw [mul_sub,hD]
    nlinarith only [hS,hId e]
  have hRec : 1/(d+1) < 1/d :=
    one_div_lt_one_div_of_lt hd (by linarith)
  have hTw : 1/(d+1) = 2*(1/(2*(d+1))) := by
    field_simp [show (d+1)≠0 by linarith]
    <;> ring
  rw [hTw] at hRec
  linarith only [hRec,hLow,hΔ]

/-- Explicit numerical terminal optimization for Part III. The remaining
    work is to obtain the quantitative global cross-sample charge, not
    to guess the leading coefficient. -/
theorem half_coefficient_terminal (k γ a b r u v T ε : ℝ)
    (hk : 4 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hε : 0 ≤ ε)
    (hUV : u+v ≤ 2)
    (hRelation : 2*u=1-a+b)
    (hClosure : γ*a+T ≤ 2*(1-γ)-2*(k-1)/k*(u+v))
    (hRigid : (a-b+r-4*v)/2-ε/k ≤ T) :
    γ ≤ 1/2+(2+ε/2)/k := by
  have hkP : 0 < k := by linarith
  have hCoef : 2*(k-1)/k = 2-2/k := by field_simp [ne_of_gt hkP] <;> ring
  rw [hCoef] at hClosure
  have hUse := mul_le_mul_of_nonneg_left hUV (show 0 ≤ 2/k by positivity)
  have hA : γ*(2+a) ≤ (1/2)*(2+a) + (4+ε)/k := by
    have hNum : (4+ε)/k = (2/k)*2+ε/k := by ring
    rw [hNum]
    nlinarith only [hClosure,hRigid,hRelation,hUse,hb,hr]
  have hDivide : 0 < 2+a := by linarith
  apply le_of_mul_le_mul_right _ hDivide
  have hCo : 0 ≤ (2+ε/2)/k := by positivity
  have hX := mul_nonneg hCo ha
  have hEq : (4+ε)/k = 2*((2+ε/2)/k) := by ring
  rw [hEq] at hA
  nlinarith only [hA,hX]

#print axioms close_plane_lines_all_large
#print axioms half_coefficient_terminal
end
end MatroidBounds
