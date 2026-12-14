import Suite.MatroidV22PrivateSimultaneousRounding

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype V] [DecidableEq E] [DecidableEq V]

/-- The effect of contraction clipping in PRIVATE SLOTS §4 is charged
group by group. The clipped vector need not be integral. -/
theorem private_clipped_group_rounding_budget
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (H : Finset V)
    (hVars : ∀ a∈A,ed a⊆H) (hx : ∀ a∈A,0≤x a)
    (hUnit : ∀ v,rankLoad x (A.filter (fun a => v∈ed a))≤1)
    (p q : V → ℝ) (hq : ∀ v,0≤q v) (hp : ∀ v,p v≤1) (hle : ∀ v,q v≤p v)
    (ε R retained : ℝ) (hε : 0≤ε)
    (hRet : (∑ a∈A,x a*(∏ v∈ed a,q v))-2*ε*(∑ v∈H,(1-(q v)^2))-R≤retained) :
    let D := ∑ v∈H,(p v-q v)
    (∑ a∈A,x a*(∏ v∈ed a,p v))-2*ε*(∑ v∈H,(1-(p v)^2))-(1+4*ε)*D-R≤retained := by
  classical
  let q' (v : V) := if v∈H then q v else p v
  have hp0 (v : V) : 0≤p v := (hq v).trans (hle v)
  have hq' (v : V) : 0≤q' v := by by_cases h : v∈H <;> simp [q',h,hq,hp0]
  have hle' (v : V) : q' v≤p v := by by_cases h : v∈H <;> simp [q',h,hle]
  have hEq : (∑ a∈A,x a*(∏ v∈ed a,q' v))=∑ a∈A,x a*(∏ v∈ed a,q v) := by
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    exact Finset.prod_congr rfl (fun v hv => by simp [q',hVars a ha hv])
  have hD : (∑ v : V,(p v-q' v))=∑ v∈H,(p v-q v) := by
    have h : ∀ v,p v-q' v=if v∈H then p v-q v else 0 := by
      intro v
      by_cases hv : v∈H <;> simp [q',hv]
    simp_rw [h,← Finset.sum_filter]
    rw [show ((Finset.univ : Finset V).filter (fun v => v∈H))=H by ext v; simp]
  have hLoss := private_monomial_group_clip_loss A ed x p q' hx hq' hp hle' hUnit
  rw [hEq,hD] at hLoss
  have hPen : (∑ v∈H,(1-(q v)^2))-(∑ v∈H,(1-(p v)^2))≤2*(∑ v∈H,(p v-q v)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have hh := mul_le_mul_of_nonneg_left (show p v+q v≤2 by linarith only [hp v,hle v])
      (sub_nonneg.mpr (hle v))
    nlinarith only [hh]
  have hPen' := mul_le_mul_of_nonneg_left hPen (show 0≤2*ε by positivity)
  dsimp only
  linarith only [hPen',hLoss,hRet]

/-- Explicit positive mass for the clipped Section 4 survival inequality:
there is no limit argument hidden in "sufficiently large". -/
theorem private_clipped_mass_positive
    (d W η Λ D : ℝ) (hd : 100000≤d) (hW : W=d-η) (hη : 0≤η ∧ η≤1/100)
    (hΛ : Λ≤2*((d+1)*η+1)) (hD : D≤3*(d+1)/5) :
    0<W-4*Λ-(1+4*(1/16))*D-12300 := by
  have hh := mul_le_mul_of_nonneg_left hη.2 (show 0≤d+1 by linarith)
  linarith only [hd,hW,hη.2,hΛ,hD,hh]

#print axioms private_clipped_group_rounding_budget
#print axioms private_clipped_mass_positive
end
end MatroidBounds
