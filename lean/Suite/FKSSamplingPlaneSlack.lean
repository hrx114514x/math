import Suite.FKSSamplingUniformPlane

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sum_restricted_plane_load (ed : E → Finset V) (x : E → ℝ) (A : Finset V) :
    (∑ v∈A,MatroidBounds.rankLoad x (vertexRow ed v)) =
      ∑ f, ((A∩ed f).card:ℝ)*x f := by
  classical
  simp only [MatroidBounds.rankLoad,vertexRow,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have H : A.filter (fun v => v∈ed f)=A∩ed f := by
    ext v
    simp
  rw [H]

theorem actual_plane_total_slack (ed : E → Finset V) (x : E → ℝ) (k : ℕ)
    (P : SupportedPlane ed (fun _ => 1/(k:ℝ))) (hK : P.k=k) :
    (∑ v∈usedVertices ed, (1-MatroidBounds.rankLoad x (vertexRow ed v))) =
      (k:ℝ)*(rankFactor k-∑ e,x e) := by
  classical
  have hk : 2≤k := hK ▸ P.two_le
  have hn : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have H (f : E) : (usedVertices ed∩ed f).card=k := by
    have hsub : ed f⊆usedVertices ed := fun v hv =>
      Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hv⟩
    rw [Finset.inter_eq_right.mpr hsub,P.rank_exact,hK]
  have Hcount : (usedVertices ed).card=k*(k-1)+1 := by simpa only [hK] using P.point_count
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Hcount,
    sum_restricted_plane_load]
  simp_rw [H,← Finset.mul_sum]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one,rankFactor]
  field_simp
  ring

theorem plane_line_load_identity (ed : E → Finset V) (x : E → ℝ) (k : ℕ)
    (P : SupportedPlane ed (fun _ => 1/(k:ℝ))) (hK : P.k=k) (e : E) :
    (∑ v∈ed e,MatroidBounds.rankLoad x (vertexRow ed v)) = (∑ f,x f)+((k:ℝ)-1)*x e := by
  classical
  rw [sum_restricted_plane_load]
  calc
    _ = ∑ f, (x f + if f=e then ((k:ℝ)-1)*x f else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases H : f=e
      · subst f
        rw [Finset.inter_self,P.rank_exact,hK,if_pos rfl]
        ring
      · rw [P.line_intersection e f (Ne.symm H),Nat.cast_one,one_mul,if_neg H,add_zero]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Near-plane line weights, with actual degree sums and point-capacity
    slacks, i.e. the detector's two-sided bounds. -/
theorem actual_plane_each_line_near_uniform (ed : E → Finset V) (x : E → ℝ) (k : ℕ)
    (P : SupportedPlane ed (fun _ => 1/(k:ℝ))) (hK : P.k=k) (hx : Feasible ed x) (e : E) :
    let β := rankFactor k-∑ f,x f
    1/(k:ℝ)-β≤x e ∧ x e≤1/(k:ℝ)+β/((k:ℝ)-1) := by
  classical
  let β := rankFactor k-∑ f,x f
  let load (v : V) := MatroidBounds.rankLoad x (vertexRow ed v)
  have hk : (2:ℝ)≤k := by exact_mod_cast (show 2≤k from hK ▸ P.two_le)
  have hPos : 0 < (k:ℝ)-1 := by linarith only [hk]
  have hK0 : (k:ℝ)≠0 := by positivity
  have hLeak : (∑ v∈ed e,(1-load v))≤(k:ℝ)*β := by
    have hSub : ed e⊆usedVertices ed := fun v hv =>
      Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,hv⟩
    have H := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun v _ _ => sub_nonneg.mpr (hx.2 v))
    exact H.trans_eq (actual_plane_total_slack ed x k P hK)
  have hUpper : (∑ v∈ed e,load v)≤(k:ℝ) := by
    have H := Finset.sum_le_sum (s:=ed e) (fun v _ => hx.2 v)
    simpa [Finset.sum_const,nsmul_eq_mul,P.rank_exact,hK] using H
  have HH := plane_line_load_identity ed x k P hK e
  change (∑ v∈ed e,load v)=_ at HH
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,P.rank_exact,hK,mul_one,HH] at hLeak
  rw [HH] at hUpper
  have hM : (∑ f,x f)=rankFactor k-β := by dsimp [β]; ring
  rw [hM] at hLeak hUpper
  have Hrank : (k:ℝ)-rankFactor k = ((k:ℝ)-1)/(k:ℝ) := by unfold rankFactor; field_simp <;> ring
  have Hrank' : (k:ℝ)-rankFactor k = ((k:ℝ)-1)*(1/(k:ℝ)) := by rw [Hrank]; ring
  change 1/(k:ℝ)-β≤x e ∧ x e≤1/(k:ℝ)+β/((k:ℝ)-1)
  refine ⟨?_,?_⟩
  · apply (le_of_mul_le_mul_left _ hPos)
    have H : ((k:ℝ)-1)*(1/(k:ℝ)-β)-((k:ℝ)-1)*x e =
        ((k:ℝ)-(rankFactor k-β+((k:ℝ)-1)*x e))-(k:ℝ)*β := by
      calc
        _ = ((k:ℝ)-1)*(1/(k:ℝ))-((k:ℝ)-1)*β-((k:ℝ)-1)*x e := by ring
        _ = _ := by rw [← Hrank']; ring
    exact sub_nonpos.mp (H.symm ▸ sub_nonpos.mpr hLeak)
  · apply (le_of_mul_le_mul_left _ hPos)
    have HE : ((k:ℝ)-1)*(β/((k:ℝ)-1))=β := by
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hPos.ne']
    rw [mul_add,HE,← Hrank']
    have H : ((k:ℝ)-1)*x e-((k:ℝ)-rankFactor k+β) =
        (rankFactor k-β+((k:ℝ)-1)*x e)-(k:ℝ) := by ring
    exact sub_nonpos.mp (H.symm ▸ sub_nonpos.mpr hUpper)

#print axioms actual_plane_total_slack
#print axioms actual_plane_each_line_near_uniform
end
end FKS
