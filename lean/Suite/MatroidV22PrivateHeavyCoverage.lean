import Suite.MatroidV22PrivateLabelSlack

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- Private slots §2 without assuming a genuine clique: the exact
intersection-excess identity counts each covered label once. -/
theorem private_heavy_cover_and_pair_budget
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ b∈A,0≤x b)
    (a : E) (k C : ℝ) (hK : ((ed a).card:ℝ)=k)
    (p : V → ℝ) (hP : ∀ v,p v=rankLoad x (A.filter (fun b => v∈ed b)))
    (hCap : ∀ v,p v≤1)
    (hCov : k-C≤rankLoad x (A.filter (fun b => (ed a∩ed b).Nonempty))) :
    (∑ v∈ed a,(1-p v))≤C ∧
      (∑ b∈A,x b*max (0:ℝ) (((ed a∩ed b).card:ℝ)-1))≤C := by
  classical
  let cover (b : E) := (ed a∩ed b).Nonempty
  have hVol : (∑ v∈ed a,p v)=∑ b∈A,x b*((ed a∩ed b).card:ℝ) := by
    simp_rw [hP,rankLoad,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_filter,show (ed a).filter (fun v => v∈ed b)=ed a∩ed b by ext v; simp,
      Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hEq (b : E) : (max (0:ℝ) (((ed a∩ed b).card:ℝ)-1)) =
      ((ed a∩ed b).card:ℝ)-(if cover b then 1 else 0) := by
    by_cases h : cover b
    · have hh : (1:ℝ)≤(ed a∩ed b).card := by exact_mod_cast Finset.card_pos.mpr h
      rw [if_pos h,max_eq_right (sub_nonneg.mpr hh)]
    · have he : ed a∩ed b=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [if_neg h,he]
      norm_num
  have hBudget : (∑ b∈A,x b*max (0:ℝ) (((ed a∩ed b).card:ℝ)-1)) =
      (∑ v∈ed a,p v)-rankLoad x (A.filter cover) := by
    simp_rw [hEq,mul_sub,Finset.sum_sub_distrib,← hVol]
    congr 1
    rw [rankLoad,Finset.sum_filter]
    exact Finset.sum_congr rfl (fun b _ => by by_cases h : (ed a∩ed b).Nonempty <;> simp [cover,h])
  have hLow : rankLoad x (A.filter cover)≤∑ v∈ed a,p v := by
    -- Each covered label contributes at least one incidence.
    rw [hVol,rankLoad,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro b hb
    by_cases h : cover b
    · rw [if_pos h]
      have hh : (1:ℝ)≤(ed a∩ed b).card := by exact_mod_cast Finset.card_pos.mpr h
      simpa using mul_le_mul_of_nonneg_left hh (hx b hb)
    · rw [if_neg h]
      exact mul_nonneg (hx b hb) (by positivity)
  have hUpper : (∑ v∈ed a,p v)≤k := by
    have hh := Finset.sum_le_sum (s := ed a) (fun v _ => hCap v)
    simpa [hK] using hh
  constructor
  · rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,hK]
    linarith only [hCov,hLow]
  · linarith only [hCov,hUpper,hBudget]

#print axioms private_heavy_cover_and_pair_budget
end
end MatroidBounds
