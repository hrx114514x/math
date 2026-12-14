import Suite.MatroidV22PrivateNearSlack

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq E] [DecidableEq V]

/-- The full ordered-pair second-moment identity, including diagonal
contributions and all overlap multiplicities. -/
theorem private_overlap_second_moment
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ)
    (K : ℝ) (hK : ∀ a∈A,((ed a).card:ℝ)=K) :
    (∑ v : V,(rankLoad x (A.filter (fun a => v∈ed a)))^2) =
      K*(∑ a ∈ A,(x a)^2) +
        (∑ a∈A,∑ b∈A.erase a,x a*x b*((ed a∩ed b).card:ℝ)) := by
  classical
  let q (v : V) (a : E) := if v∈ed a then x a else 0
  have hP (v : V) : rankLoad x (A.filter (fun a => v∈ed a)) = ∑ a∈A,q v a :=
    Finset.sum_filter (fun a => v∈ed a) x
  have hTerm (a b : E) : (∑ v : V,q v a*q v b)=x a*x b*((ed a∩ed b).card:ℝ) := by
    have he (v : V) : q v a*q v b=if v∈ed a∩ed b then x a*x b else 0 := by
      by_cases ha : v∈ed a <;> by_cases hb : v∈ed b <;> simp [q,ha,hb]
    simp_rw [he]
    rw [← Finset.sum_filter]
    rw [show ((Finset.univ : Finset V).filter (fun v => v∈ed a∩ed b))=ed a∩ed b by ext v; simp]
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hFull : (∑ v : V,(rankLoad x (A.filter (fun a => v∈ed a)))^2) =
      ∑ a∈A,∑ b∈A,x a*x b*((ed a∩ed b).card:ℝ) := by
    calc
      _ = ∑ v : V,∑ a∈A,∑ b∈A,q v a*q v b := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hP,pow_two,Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = ∑ a∈A,∑ b∈A,∑ v : V,q v a*q v b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = _ := by simp_rw [hTerm]
  rw [hFull,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_erase_add _ _ ha, Finset.inter_self,hK a ha]
  ring

/-- Express the distinct-pair overlap sum through the excess over one
and the squared total mass, then obtain the exact slack identity. -/
theorem private_overlap_slack_identity
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ)
    (K : ℝ) (hK : ∀ a∈A,((ed a).card:ℝ)=K) :
    let p (v : V) := rankLoad x (A.filter (fun a => v∈ed a))
    let W := rankLoad x A
    let M := ∑ a∈A,∑ b∈A.erase a,x a*x b*(((ed a∩ed b).card:ℝ)-1)
    (∑ v : V,p v*(1-p v)) = K*W-W^2-(K-1)*(∑ a∈A,(x a)^2)-M := by
  classical
  dsimp only
  let p (v : V) := rankLoad x (A.filter (fun a => v∈ed a))
  have hVol : (∑ v : V,p v)=K*rankLoad x A := by
    simp only [p,rankLoad,Finset.sum_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_filter]
    simp [hK a ha,nsmul_eq_mul]
  have hDistinct :
      (∑ a∈A,∑ b∈A.erase a,x a*x b) = (rankLoad x A)^2 - (∑ a∈A,(x a)^2) := by
    unfold rankLoad
    rw [pow_two,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum,← Finset.sum_erase_add _ _ ha,pow_two]
    ring
  have hOverlap := private_overlap_second_moment A ed x K hK
  have hExpand :
      (∑ a∈A,∑ b∈A.erase a,x a*x b*((ed a∩ed b).card:ℝ)) =
      (∑ a∈A,∑ b∈A.erase a,x a*x b*(((ed a∩ed b).card:ℝ)-1)) +
        ∑ a∈A,∑ b∈A.erase a,x a*x b := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
    ring
  change (∑ v : V,p v*(1-p v)) = _
  simp_rw [mul_sub, mul_one,← pow_two,Finset.sum_sub_distrib]
  linarith only [hVol,hDistinct,hOverlap,hExpand]

#print axioms private_overlap_second_moment
#print axioms private_overlap_slack_identity
end
end MatroidBounds
