import Suite.PrattResumeLabelAbsentAffineResidues

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Exact relative penalty of the extra omitted-band roots in the
unmarked sieve. The prime-test root is removed only when p divides d. -/
theorem pratt_label_unmarked_density_penalty (P : Finset ℕ) (d : ℕ) (A B : ℕ→Prop)
    (hP : ∀ p∈P,p.Prime) :
    (∏ p∈P,(1-((prattLabelAbsentAndAffineResidues d p (A p) (B p)).card:ℝ)/(p:ℝ)))≤
      (∏ p∈P,(1-(if B p ∧ ¬p∣d then (1:ℝ) else 0)/(p:ℝ)))*
      Real.exp (-(∑ p∈P.filter A,1/(p:ℝ))) := by
  classical
  let a (p : ℕ) : ℝ := if A p then 1 else 0
  let b (p : ℕ) : ℝ := if B p ∧ ¬p∣d then 1 else 0
  have Hcard (p : ℕ) (hp : p∈P) :
      ((prattLabelAbsentAndAffineResidues d p (A p) (B p)).card:ℝ)=a p+b p := by
    rw [pratt_label_absent_and_affine_card d p (hP p hp),Nat.cast_add]
    by_cases ha : A p <;> by_cases hb : B p ∧ ¬p∣d <;> simp [a,b,ha,hb]
  have ha0 (p : ℕ) : 0≤a p := by unfold a; split <;> norm_num
  have ha1 (p : ℕ) : a p≤1 := by unfold a; split <;> norm_num
  have hb0 (p : ℕ) : 0≤b p := by unfold b; split <;> norm_num
  have hb1 (p : ℕ) : b p≤1 := by unfold b; split <;> norm_num
  have hc (p : ℕ) (hp : p∈P) : (2:ℝ)≤p := by exact_mod_cast (hP p hp).two_le
  have Hnn (p : ℕ) (hp : p∈P) : 0≤1-(a p+b p)/(p:ℝ) := by
    have H : a p+b p≤(p:ℝ) := by linarith only [ha1 p,hb1 p,hc p hp]
    exact sub_nonneg.mpr ((div_le_one (by linarith only [hc p hp])).mpr H)
  have Hr (p : ℕ) (hp : p∈P) : 1-(a p+b p)/(p:ℝ) ≤
      (1-b p/(p:ℝ))*Real.exp (-a p/(p:ℝ)) := by
    have H : 0≤(a p/(p:ℝ))*(b p/(p:ℝ)) := by positivity
    have HB : 0≤1-b p/(p:ℝ) := sub_nonneg.mpr
      ((div_le_one (by linarith only [hc p hp])).mpr (by linarith only [hb1 p,hc p hp]))
    calc
      _ = (1-b p/(p:ℝ))*(1-a p/(p:ℝ))-(a p/(p:ℝ))*(b p/(p:ℝ)) := by ring
      _ ≤ (1-b p/(p:ℝ))*(1-a p/(p:ℝ)) := sub_le_self _ H
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have HE := Real.add_one_le_exp (-a p/(p:ℝ))
        convert HE using 1 <;> ring) HB
  let N := ∏ p∈P,(1-b p/(p:ℝ))
  have HE : (∏ p∈P,Real.exp (-a p/(p:ℝ)))=Real.exp (-(∑ p∈P.filter A,1/(p:ℝ))) := by
    rw [←Real.exp_sum,Finset.sum_filter]
    congr 1
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    unfold a
    split <;> simp [div_eq_mul_inv]
  calc
    _ = ∏ p∈P,(1-(a p+b p)/(p:ℝ)) :=
      Finset.prod_congr rfl (fun p hp=>by rw [Hcard p hp])
    _ ≤ ∏ p∈P,(1-b p/(p:ℝ))*Real.exp (-a p/(p:ℝ)) :=
      Finset.prod_le_prod Hnn Hr
    _ = _ := by rw [Finset.prod_mul_distrib,HE]

#print axioms pratt_label_unmarked_density_penalty
end
end Pratt
