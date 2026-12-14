import Suite.PrattResumeLabelReindexCofactor
import Suite.PrattResumeLabelActualBands

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelDyadicDifference (X : ℕ) (w : ℝ) (n : ℕ) : ℝ :=
  if X<n ∧ n≤2*X then prattLabelVonMangoldt n-prattLabelCramer w n else 0

private theorem pratt_label_product_positive (C κ U : ℝ) (T : Finset ℕ) {a : ℕ}
    (ha : a∈prattLabelBandProducts C κ U T) : 0<a := by
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp ha
  exact Finset.prod_pos (fun i _=>((pratt_label_band_mem C κ U i.val (u i).val).mp (u i).property).1.pos)

/-- Exact two changes of variables m=a*v and h=d*v in the actual weighted
band discrepancy. All endpoint restrictions are preserved. -/
theorem pratt_label_marked_actual_reindex (C κ : ℝ) (X : ℕ) (T : Finset ℕ) (w : ℝ)
    (W ρ : ℕ→ℝ) :
    (∑ d∈Finset.Icc 1 (2*X),∑ m∈Finset.Icc 1 (2*X),
      ∑ a∈(prattLabelBandProducts C κ (Real.log (X:ℝ)) T).filter (fun a=>a∣m),
      W d*ρ (m/a)*prattLabelDyadicDifference X w (d*m+1)) =
    ∑ h∈Finset.Icc 1 (2*X),prattMarkedCoefficient W ρ h*prattLabelCofactorRow C κ X T w h := by
  classical
  let N := 2*X
  let I := Finset.Icc 1 N
  let P := prattLabelBandProducts C κ (Real.log (X:ℝ)) T
  let F := prattLabelDyadicDifference X w
  have F0 (n : ℕ) (hn : N<n) : F n=0 :=
    if_neg (fun H : X<n ∧ n≤2*X=>not_lt_of_ge H.2 hn)
  have Hm (d : ℕ) (hd : d∈I) (a : ℕ) (ha : a∈P) :
      (∑ m∈I.filter (fun m=>a∣m),W d*ρ (m/a)*F (d*m+1)) =
      ∑ v∈I,W d*ρ v*F (a*(d*v)+1) := by
    have ha0 := pratt_label_product_positive C κ (Real.log (X:ℝ)) T ha
    have H1 : (∑ m∈I.filter (fun m=>a∣m),W d*ρ (m/a)*F (d*m+1)) =
        ∑ m∈I.filter (fun m=>a∣m),W d*ρ (m/a)*F (a*(d*(m/a))+1) := by
      apply Finset.sum_congr rfl
      intro m hm
      have E : a*(d*(m/a))=d*m := by
        rw [←Nat.mul_assoc,Nat.mul_comm a d,Nat.mul_assoc,
          Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]
      rw [E]
    rw [H1,pratt_label_reindex_cofactor_division N a ha0 (fun v=>W d*ρ v*F (a*(d*v)+1)),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    split
    · rfl
    · rename_i H
      have h₁ := Nat.mul_le_mul_right v (Finset.mem_Icc.mp hd).1
      simp only [Nat.one_mul] at h₁
      have h₂ := Nat.mul_le_mul_left a h₁
      rw [F0 _ (by omega),mul_zero]
  have Hr (a : ℕ) (ha : a∈P) :
      (∑ d∈I,∑ v∈I,W d*ρ v*F (a*(d*v)+1)) =
      ∑ h∈I,prattMarkedCoefficient W ρ h*F (a*h+1) := by
    have ha0 := pratt_label_product_positive C κ (Real.log (X:ℝ)) T ha
    rw [←pratt_marked_divisor_reindex N W ρ (fun h=>F (a*h+1)),←Finset.sum_product (f:=fun z : ℕ×ℕ=>W z.1*ρ z.2*F (a*(z.1*z.2)+1)),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    split
    · rfl
    · rename_i H
      have h₁ := Nat.mul_le_mul_right (z.1*z.2) ha0
      simp only [Nat.one_mul] at h₁
      rw [F0 _ (by omega),mul_zero]
  have Ex (d : ℕ) (hd : d∈I) :
      (∑ m∈I,∑ a∈P.filter (fun a=>a∣m),W d*ρ (m/a)*F (d*m+1)) =
      ∑ a∈P,∑ v∈I,W d*ρ v*F (a*(d*v)+1) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [←Finset.sum_filter]
    exact Hm d hd a ha
  change (∑ d∈I,∑ m∈I,∑ a∈P.filter (fun a=>a∣m),_) =
    ∑ h∈I,prattMarkedCoefficient W ρ h*prattLabelCofactorRow C κ X T w h
  rw [Finset.sum_congr rfl Ex,Finset.sum_comm,Finset.sum_congr rfl Hr,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  unfold prattLabelCofactorRow
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  unfold F prattLabelDyadicDifference
  split <;> simp

#print axioms pratt_label_marked_actual_reindex
end
end Pratt
