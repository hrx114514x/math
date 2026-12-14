import Suite.PrattResumeShiftedPowerTail
import Suite.PrattV14EulerProfile

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000

def pratt_euler_number (S : Finset ℕ) (f : ↥S→ℕ) : ℕ := ∏ p : ↥S,p.val^(f p)

theorem pratt_euler_number_pos (S : Finset ℕ) (hS : ∀ p∈S,p.Prime) (f : ↥S→ℕ) :
    0<pratt_euler_number S f := Finset.prod_pos (fun p _ => pow_pos (hS p.val p.prop).pos _)

theorem pratt_euler_number_factorization (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (f : ↥S→ℕ) (p : ↥S) :
    (pratt_euler_number S f).factorization p.val=f p := by
  classical
  unfold pratt_euler_number
  rw [Nat.factorization_prod (fun q _ =>pow_ne_zero _ (hS q.val q.prop).ne_zero)]
  simp only [Finsupp.finset_sum_apply,(hS _ _).factorization_pow,Finsupp.single_apply]
  rw [Finset.sum_eq_single p]
  · simp [Nat.Prime.factorization (hS p.val p.prop)]
  · intro q _ hq
    have H : q.val≠p.val := fun H=>hq (Subtype.ext H)
    simp [H, Nat.Prime.factorization (hS q.val q.prop)]
  · simp

theorem pratt_euler_number_injective (S : Finset ℕ) (hS : ∀ p∈S,p.Prime) :
    Function.Injective (pratt_euler_number S) := by
  intro a b h
  funext p
  rw [←pratt_euler_number_factorization S hS a p,h,pratt_euler_number_factorization S hS b p]

/-- Finite positive Euler box at exponent 1+ε is bounded by the full
    elementary shifted power sum, via unique factorization of the actual
    prime-power integers rather than a formal Euler-product axiom. -/
theorem pratt_shifted_euler_box (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (ε : ℝ) (hε : 0<ε) (K : ℕ) :
    (∏ p : ↥S, ∑ j∈Finset.range K, ((p.val:ℝ)^(-1-ε))^j)≤1+1/ε := by
  classical
  let F (f : ↥S→Fin K) : ℕ := pratt_euler_number S (fun p => (f p).val)-1
  have hF₀ (f : ↥S→Fin K) : F f+1 = pratt_euler_number S (fun p => (f p).val) :=
    Nat.succ_pred_eq_of_pos (pratt_euler_number_pos S hS _)
  have hInj : Function.Injective F := by
    intro f g h
    have H := congrArg (fun m : ℕ => m+1) h
    change F f+1=F g+1 at H
    rw [hF₀,hF₀] at H
    have H' := pratt_euler_number_injective S hS H
    funext p
    exact Fin.ext (congrFun H' p)
  let W := (Finset.univ : Finset (↥S→Fin K)).image F
  have hw (f : ↥S→Fin K) :
      (∏ p : ↥S, ((p.val:ℝ)^(-1-ε))^((f p).val)) = ((F f+1:ℕ):ℝ)^(-1-ε) := by
    rw [hF₀,pratt_euler_number,Nat.cast_prod,← Real.finset_prod_rpow]
    · apply Finset.prod_congr rfl
      intro p _
      rw [Nat.cast_pow,← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_natCast_mul (by positivity),mul_comm]
    · intro p _
      positivity
  have HS :
      (∑ j ∈ W, ((j+1:ℕ):ℝ)^(-1-ε)) ≤ 1+1/ε := by
    let M := W.sup id+1
    have Hsub : W⊆Finset.range M := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj))
    exact (Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun _ _ _=>by positivity)).trans
      (pratt_shifted_power_sum ε hε M)
  calc
    _ = ∏ p : ↥S, ∑ j : Fin K, ((p.val:ℝ)^(-1-ε))^j.val := by
      simp only [Fin.sum_univ_eq_sum_range]
    _ = ∑ f : ↥S→Fin K, ∏ p : ↥S, ((p.val:ℝ)^(-1-ε))^((f p).val) := Fintype.prod_sum _
    _ = ∑ f : ↥S→Fin K, ((F f+1:ℕ):ℝ)^(-1-ε) := Finset.sum_congr rfl (fun f _ => hw f)
    _ = ∑ j ∈ W, ((j+1:ℕ):ℝ)^(-1-ε) := by unfold W; rw [Finset.sum_image hInj.injOn]
    _ ≤ _ := HS

#print axioms pratt_shifted_euler_box
end
end Pratt
