import Suite.MatroidV10RigidityFullGroup
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- Quantitative stability §8: count the slacks on each line, then swap
the sum over lines and points. The result is absolute (ℓ¹) line error. -/
theorem sparse_plane_line_l1
    (edge : E → Finset V) (w : E → ℝ) (s : V → ℝ)
    (d k Δ : ℝ) (hd : 0<d) (hΔ : 0≤Δ)
    (hS : ∀ v,0≤s v)
    (hCount : (Fintype.card E:ℝ)=d*d)
    (hDegree : ∀ v, ((FKS.vertexRow edge v).card:ℝ)≤d)
    (hSlack : (∑ v : V,s v)=k*Δ)
    (hLine : ∀ e,1-d*w e=(∑ v ∈ edge e,s v)-Δ) :
    (∑ e : E, |w e-1/d|)≤(k+d)*Δ := by
  classical
  have hSingle (e : E) : d*|w e-1/d| ≤ (∑ v ∈ edge e,s v)+Δ := by
    have hId : d*(w e-1/d) = Δ-(∑ v ∈ edge e,s v) := by
      have hz : d*(1/d)=1 := by field_simp [hd.ne']
      rw [mul_sub,hz]
      linarith only [hLine e]
    rw [show d * |w e - 1/d| = |d*(w e - 1/d)| by simp [abs_mul,abs_of_pos hd],hId]
    have hNon : 0 ≤ ∑ v ∈ edge e,s v := Finset.sum_nonneg (fun v _ => hS v)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hSwap : (∑ e : E,∑ v ∈ edge e,s v) =
      ∑ v : V, ((FKS.vertexRow edge v).card:ℝ)*s v := by
    have hExpand (e : E) :
        (∑ v ∈ edge e,s v)=∑ v : V,if v∈edge e then s v else 0 := by
      rw [← Finset.sum_filter]
      simp
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  have hDG : (∑ e : E,∑ v ∈ edge e,s v) ≤ d*(k*Δ) := by
    rw [hSwap,← hSlack,Finset.mul_sum]
    exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hDegree v) (hS v))
  have hU := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ => hSingle e)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hCount] at hU
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [hU,hDG]

#print axioms sparse_plane_line_l1
end
end MatroidBounds
