import Suite.FKSCriticalNeighborhood

namespace FKS
open Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

structure PartiteCriticalActualLaw (edges : E→Finset V) (y : E→ℝ) where
  t : ℝ
  w : E→ℝ
  p : Finset E→ℝ
  t0 : 0<t
  t1 : t<1
  y_pos : ∀ e,0<y e
  w_pos : ∀ e,0<w e
  valid : Law edges p
  exact_marginals : ∀ e,marginal p e=t*y e
  optimal : ∀ m,0<p m→MaximalWeight edges w m
  closed_local_mass : ∀ e,1≤∑ f∈closedNeighbors edges e,marginal p f
  closed_target_mass : ∀ e,1<∑ f∈closedNeighbors edges e,y f
  surplus_pos : 0<closedSurplus edges y
  surplus_strict : closedSurplus edges (t•y)<t^2*closedSurplus edges y

/-- The source partite radial construction is valid for its actual
edge-dependent target. No extreme point or FKS-specific discount is
postulated. All strict inequalities hold for the actual price law. -/
theorem partite_critical_actual_of_single_deletion
    (edges : E→Finset V) (he : ∀ e,(edges e).Nonempty)
    (y : E→ℝ) (y0 : ∀ e,0≤y e) (fail : y∉LawHull edges)
    (deletion : ∀ e,eraseCoord y e∈LawHull edges) :
    Nonempty (PartiteCriticalActualLaw edges y) := by
  classical
  letI : Nonempty E := by
    by_contra hE
    letI := not_nonempty_iff.mp hE
    exact fail (lawHull_simplex edges y (fun i=>isEmptyElim i) (by simp))
  have hy (e : E) : 0<y e := by
    by_contra! B
    have z : y e=0 := le_antisymm B (y0 e)
    have D : eraseCoord y e=y := by
      funext i
      by_cases hi : i=e
      · subst i; simp [eraseCoord,z]
      · simp [eraseCoord,hi]
    exact fail (D ▸ deletion e)
  obtain ⟨t,ht0,ht1,hmem,hboundary⟩ := lawHull_radial_contact edges y y0 fail
  obtain ⟨w,hw,hmax⟩ := lawHull_support_objective edges (t•y) hboundary
  have wn (e : E) : 0≤w e := by
    have h := hmax _ (lawHull_erase_coord edges (t•y) hmem e)
    rw [objective_erase] at h
    have H : 0≤w e*(t*y e) := by
      change objective w (t•y)-w e*(t*y e)≤objective w (t•y) at h
      linarith only [h]
    exact nonneg_of_mul_nonneg_left H (mul_pos ht0 (hy e))
  have nz : ∃ e,w e≠0 := by
    by_contra! C
    exact hw (funext C)
  obtain ⟨e,ne⟩:=nz
  have py : 0<objective w y := Finset.sum_pos'
    (fun i _=>mul_nonneg (wn i) (y0 i))
    ⟨e,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (wn e) (Ne.symm ne)) (hy e)⟩
  have wp (e : E) : 0<w e := by
    by_contra! d
    have W : w e=0 := le_antisymm d (wn e)
    have P := hmax _ (deletion e)
    change objective w (fun i=>if i=e then 0 else y i)≤objective w (t•y) at P
    rw [objective_erase,objective_smul,W,zero_mul,sub_zero] at P
    nlinarith only [P,mul_pos (sub_pos.mpr ht1) py]
  obtain ⟨p,law,marg⟩:=hmem
  have lawM : marginal p=t•y := funext marg
  have opt : ∀ m,0<p m→MaximalWeight edges w m := by
    intro m hm
    refine ⟨law.2.2 _ hm,equal_face_support edges p law w ?_ _ hm⟩
    simpa only [lawM] using hmax
  have lmass e := law_meets_neighborhood edges he w wp p law opt e
  have target (e : E) : 1<∑ f∈closedNeighbors edges e,y f := by
    have h := lmass e
    simp only [marg,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum] at h
    by_contra! h1
    have h2 := mul_le_mul_of_nonneg_left h1 ht0.le
    linarith only [h,h2,ht1]
  obtain ⟨s0,ss⟩:=critical_surplus_strict edges y hy target t ht0 ht1
  exact ⟨⟨t,w,p,ht0,ht1,hy,wp,law,marg,opt,lmass,target,s0,ss⟩⟩

#print axioms partite_critical_actual_of_single_deletion
end
end FKS
