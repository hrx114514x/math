import Suite.PrattResumeLongLinkWeight
import Suite.PrattResumeAttachHarmonic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

private theorem union_nonneg_sum {α : Type*} [DecidableEq α] (S T : Finset α) (w : α→ℝ)
    (h : ∀ x,0≤w x) :
    ∑ x∈S∪T,w x ≤ (∑ x∈S,w x)+(∑ x∈T,w x) := by
  have H : (∑ x∈S∪T,w x)+(∑ x∈S∩T,w x)=(∑ x∈S,w x)+(∑ x∈T,w x) := Finset.sum_union_inter
  have H₀ : 0≤∑ x∈S∩T,w x := Finset.sum_nonneg (fun x _=>h x)
  linarith only [H,H₀]

theorem pratt_biUnion_nonneg_sum {α β : Type*} [DecidableEq β] (I : Finset α)
    (S : α→Finset β) (w : β→ℝ) (h : ∀ x,0≤w x) :
    ∑ x∈I.biUnion S,w x ≤ ∑ i∈I,∑ x∈S i,w x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    exact (union_nonneg_sum _ _ w h).trans (add_le_add_left ih _)

private theorem log_weight_nonnegative (σ p : ℕ) : 0≤prattLogWeight σ p := by
  have H : 0≤Real.log (p:ℝ) := by
    by_cases h : p=0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  unfold prattLogWeight
  positivity

theorem pratt_first_link_harmonic (σ q m : ℕ) (hq : 1<q) (hm : 1≤m) :
    prattLogWeight σ (m*q+1)≤prattLogWeight σ q*(1/(m:ℝ)) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hm' : (1:ℝ)≤m := by exact_mod_cast hm
  have hu : 0<Real.log (q:ℝ) := Real.log_pos hq'
  have hv : 0≤Real.log (m:ℝ) := Real.log_nonneg hm'
  have hW : 0<prattLogWeight σ q := by unfold prattLogWeight; positivity
  have H := pratt_dyadic_weight_pointwise σ q m m hq hm (le_refl m)
  have hTilt : (Real.log (q:ℝ)/(Real.log (q:ℝ)+Real.log (m:ℝ)))^σ≤1 := by
    have H : Real.log (q:ℝ)/(Real.log (q:ℝ)+Real.log (m:ℝ))≤1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) H σ
  have K : prattLogWeight σ (m*q+1)/prattLogWeight σ q≤1/(m:ℝ) :=
    H.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hTilt (by positivity : 0≤1/(m:ℝ)))
  exact ((div_le_iff₀ hW).mp K).trans_eq (mul_comm _ _)

/-- The source's last-exception transfer, for actual log-tilted prime
    weights, an unrestricted first multiplier, and arbitrary complete
    good-continuation endpoint families. Repeated endpoint witnesses
    do not invalidate counting. -/
theorem pratt_last_exception_transfer (σ M : ℕ) (E : Finset ℕ)
    (A : ℕ→Finset ℕ) (T : ℕ→ℕ→Finset ℕ) (B : ℝ)
    (hE : ∀ q∈E,1<q) (hA : ∀ q∈E,∀ m∈A q,1≤m ∧ m≤M)
    (hB : 0≤B)
    (hT : ∀ q∈E,∀ m∈A q,
      ∑ p∈T q m,prattLogWeight σ p≤B*prattLogWeight σ (m*q+1)) :
    ∑ p∈E ∪ (E.biUnion (fun q=>(A q).biUnion (T q))),prattLogWeight σ p ≤
      (1+B*(1+Real.log (M:ℝ)))*(∑ q∈E,prattLogWeight σ q) := by
  classical
  let w := prattLogWeight σ
  have hW := log_weight_nonnegative σ
  have HF (q : ℕ) (hq : q∈E) :
      ∑ p∈(A q).biUnion (T q),w p ≤ B*(1+Real.log (M:ℝ))*w q := by
    calc
      _ ≤ ∑ m∈A q,∑ p∈T q m,w p := pratt_biUnion_nonneg_sum _ _ _ hW
      _ ≤ ∑ m∈A q,B*(w q*(1/(m:ℝ))) := by
        apply Finset.sum_le_sum
        intro m hm
        exact (hT q hq m hm).trans (mul_le_mul_of_nonneg_left
          (pratt_first_link_harmonic σ q m (hE q hq) (hA q hq m hm).1) hB)
      _ = (B*w q)*(∑ m∈A q,1/(m:ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _=>by ring)
      _ ≤ (B*w q)*(1+Real.log (M:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB (hW q))
        simpa only [one_mul] using pratt_harmonic_multipliers_le_log (A q) M 1 (by norm_num)
          (fun m hm=>⟨(hA q hq m hm).1,(hA q hq m hm).2⟩)
      _ = _ := by ring
  calc
    _ ≤ (∑ q∈E,w q)+(∑ p∈E.biUnion (fun q=>(A q).biUnion (T q)),w p) :=
      union_nonneg_sum _ _ _ hW
    _ ≤ (∑ q∈E,w q)+(∑ q∈E,B*(1+Real.log (M:ℝ))*w q) :=
      add_le_add_left ((pratt_biUnion_nonneg_sum _ _ _ hW).trans (Finset.sum_le_sum HF)) _
    _ = _ := by rw [←Finset.mul_sum]; ring

#print axioms pratt_last_exception_transfer
end
end Pratt
