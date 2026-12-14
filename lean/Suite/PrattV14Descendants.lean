import Suite.Pratt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000

/-- Set (not multiset) of labels in the actual Pratt tree. -/
def descendantLabels (p : ℕ) : Finset ℕ :=
  if p ≤ 2 then {p}
  else insert p ((children p).attach.biUnion (fun q => descendantLabels q.1))
termination_by p
decreasing_by exact child_lt q.2

theorem self_mem_descendantLabels (p : ℕ) :
    p ∈ descendantLabels p := by
  rw [descendantLabels]
  split <;> simp

theorem descendantLabels_mono {p q : ℕ} (hq : q ∈ children p) :
    descendantLabels q ⊆ descendantLabels p := by
  have hp : 2 < p := by
    have H := child_lt hq
    have H' := (child_prime hq).two_le
    omega
  have hP : descendantLabels p = insert p ((children p).attach.biUnion (fun q => descendantLabels q.1)) := by
    rw [descendantLabels,if_neg (not_le.mpr hp)]
  rw [hP]
  intro r hr
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨q,hq⟩,Finset.mem_attach _ _,hr⟩)

theorem descendantLabels_card_le_vertices (p : ℕ) :
    (descendantLabels p).card ≤ vertices p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases H : p ≤ 2
    · rw [descendantLabels,if_pos H,vertices,if_pos H]
      simp
    · rw [descendantLabels,if_neg H,vertices,if_neg H]
      calc
        _ ≤ ((children p).attach.biUnion (fun q => descendantLabels q.1)).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ (∑ q ∈ (children p).attach,(descendantLabels q.1).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le _
        _ ≤ _ := by
          rw [Nat.add_comm 1]
          apply Nat.add_le_add_right
          exact Finset.sum_le_sum (fun q _ => ih q.val (child_lt q.property))

theorem trace_descendantLabels (f : ℕ→ℕ) (k : ℕ)
    (hC : ∀ i < k, f (i+1)=f i ∨ f (i+1) ∈ children (f i)) :
    ∀ j ≤ k, f k ∈ descendantLabels (f j) := by
  have sub (a b : ℕ) : a ≤ b → b ≤ k →
      descendantLabels (f b) ⊆ descendantLabels (f a) := by
    intro hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => Finset.Subset.rfl
    | succ b hab ih =>
        intro hb
        apply Finset.Subset.trans _ (ih (by omega))
        rcases hC b (by omega) with heq | hedge
        · rw [heq]
        · exact descendantLabels_mono hedge
  exact fun j hj => sub j k hj le_rfl (self_mem_descendantLabels _)

theorem descendantLabels_log_bound (p : ℕ) (hp : p.Prime) :
    ((descendantLabels p).card:ℝ) ≤ (2 / Real.log 2) * Real.log p := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpow : (2:ℝ)^leaves p ≤ p := by exact_mod_cast pow_leaves_le p hp
  have hln := Real.log_le_log (show (0:ℝ) < 2^leaves p by positivity) hpow
  rw [Real.log_pow] at hln
  have hcard : ((descendantLabels p).card:ℝ) ≤ 2*(leaves p:ℝ) := by
    have H := descendantLabels_card_le_vertices p
    by_cases hp2 : p=2
    · subst p
      rw [vertices_two] at H
      rw [leaf_two]
      exact_mod_cast show (descendantLabels 2).card ≤ 2*1 by omega
    · rw [vertices_eq_twice_leaves p hp (by have := hp.two_le;omega)] at H
      exact_mod_cast H
  have hdiv := (le_div_iff₀ h₂).mpr hln
  calc
    _ ≤ 2 * (leaves p:ℝ) := hcard
    _ ≤ 2 * (Real.log p/Real.log 2) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = _ := by ring

#print axioms descendantLabels_card_le_vertices
#print axioms trace_descendantLabels
#print axioms descendantLabels_log_bound
end
end Pratt
