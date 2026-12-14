import Suite.MatroidV10ReverseMultiplicity
import Suite.MatroidV10ReverseCharge

namespace MatroidBounds
open scoped BigOperators
noncomputable section
variable {E C Ω : Type} [Fintype E] [Fintype C] [Nonempty C] [Fintype Ω] [DecidableEq E]
set_option maxHeartbeats 0

/-- Original expected cheap-omission charge: orientation reversal and
    the geometric parallel-color injection bound cost by 2 E m. -/
theorem expected_parallel_omissions_budget
    (r : C → Finset E → ℕ) (q x : E → ℝ)
    (hm : ∀ c, ∀ ⦃A B⦄, A ⊆ B → r c A ≤ r c B)
    (hs : ∀ c A B, r c (A ∪ B) + r c (A ∩ B) ≤ r c A + r c B)
    (hcard : ∀ c X, r c X ≤ X.card)
    (hstep : ∀ c X e, r c (insert e X) ≤ r c X + 1)
    (μ : Ω → ℝ) (select : Ω → Finset E) (τ : ℝ)
    (hx : ∀ e, 0 ≤ x e) (hμ : ∀ o, 0 ≤ μ o)
    (hMarg : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o) = x e/τ)
    (hS : ∀ o c, r c (select o) = (select o).card)
    (hOpt : ∀ o : Ω, ∀ T : Finset E, (∀ c, r c T = T.card) → rankLoad q T ≤ rankLoad q (select o))
    (hHit : ∀ o e, e ∉ select o → ∃ c : C, r c (insert e (select o)) = r c (select o)) :
    let cheap := fun e f => q e < q f ∧ ∃ c : C, r c {f}=1 ∧ r c {e}=1 ∧ r c {f,e}≤1
    let cover := fun o c => Finset.univ.filter (fun e => r c (insert e (select o)) = r c (select o))
    (∑ o : Ω, μ o * ∑ e : E, ∑ f : E, if cheap e f ∧ f ∈ select o then x e else 0) ≤
      2 * (∑ o : Ω, μ o * duplicateMass x select cover o) := by
  classical
  dsimp only
  let cheap := fun e f => q e < q f ∧ ∃ c : C, r c {f}=1 ∧ r c {e}=1 ∧ r c {f,e}≤1
  let cover := fun o c => Finset.univ.filter (fun e => r c (insert e (select o)) = r c (select o))
  change (∑ o : Ω, μ o * ∑ e : E, ∑ f : E, if cheap e f ∧ f ∈ select o then x e else 0) ≤
      2 * (∑ o : Ω, μ o * duplicateMass x select cover o)
  rw [reverse_parallel_charge_identity x μ select τ cheap hMarg, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  rw [← mul_assoc, mul_comm 2 (μ o), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hμ o)
  rw [Finset.sum_comm]
  unfold duplicateMass
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro f _
  let T := (select o).filter (fun e => cheap e f)
  let W := Finset.univ.filter (fun c : C => r c (insert f (select o)) = r c (select o))
  have hT : (∑ e : E, if cheap e f ∧ e ∈ select o then x f else 0) =
      (T.card : ℝ)*x f := by
    rw [← Finset.sum_filter]
    have hh : Finset.univ.filter (fun e => cheap e f ∧ e ∈ select o) = T := by
      ext e
      simp [T,and_comm]
    rw [hh,Finset.sum_const,nsmul_eq_mul]
  have hW : copies (cover o) f = W.card := by
    unfold copies cover W
    congr 1
    ext c
    simp
  rw [hT,hW]
  have ⟨h1,h2⟩ := reverse_parallel_multiplicity_bound r q hm hs hcard hstep
    (select o) f (hS o) (hOpt o)
  change T.card ≤ W.card at h1
  change T.Nonempty → f ∉ select o ∧ 2 ≤ W.card at h2
  by_cases ht : T.Nonempty
  · obtain ⟨hf,hWtwo⟩ := h2 ht
    have h1r : (T.card : ℝ) ≤ W.card := by exact_mod_cast h1
    have h2r : (2 : ℝ) ≤ W.card := by exact_mod_cast hWtwo
    rw [if_pos hf]
    nlinarith only [h1r,h2r,hx f, mul_nonneg (sub_nonneg.mpr h1r) (hx f),
      mul_nonneg (sub_nonneg.mpr h2r) (hx f)]
  · have ht0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    rw [ht0]
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    by_cases hf : f ∉ select o
    · obtain ⟨c,hc⟩ := hHit o f hf
      have hWpos : (1 : ℝ) ≤ W.card := by
        exact_mod_cast (Finset.card_pos.mpr (show W.Nonempty from
          ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩))
      rw [if_pos hf]
      exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hWpos) (hx f))
    · simp [hf]

#print axioms expected_parallel_omissions_budget
end
end MatroidBounds
