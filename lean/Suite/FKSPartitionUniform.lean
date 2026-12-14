import Suite.FKSPartitionOrdinary
import Mathlib.Data.Fintype.BigOperators

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

/-- Uniform Cartesian draws project to uniform individual draws. This
proves exact finite marginals without assuming tie choices are independent
of anything dependent on the first matching. -/
theorem uniform_pi_mean_eval {I B : Type} [DecidableEq I] [Fintype I]
    [DecidableEq B] (sets : I → Finset B) (hne : ∀ i, (sets i).Nonempty)
    (i : I) (pay : B → ℝ) :
    (∑ f ∈ Fintype.piFinset sets, pay (f i)) / ((Fintype.piFinset sets).card:ℝ) =
      (∑ b ∈ sets i, pay b) / ((sets i).card:ℝ) := by
  classical
  let fs := Fintype.piFinset sets
  let n := ∏ j ∈ (Finset.univ : Finset I).erase i, (sets j).card
  have hi : ((sets i).card:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hne i).card_pos)
  have hmap (f : I → B) (hf : f ∈ fs) : f i ∈ sets i := Fintype.mem_piFinset.mp hf i
  have hsum : ∑ f ∈ fs, pay (f i) = (n:ℝ)*(∑ b ∈ sets i, pay b) := by
    calc
      _ = ∑ b ∈ sets i, ∑ _f ∈ fs.filter (fun (f : I → B) => f i = b), pay b :=
        (Finset.sum_fiberwise_of_maps_to' (g := fun (f : I → B) => f i) hmap pay).symm
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        exact congrArg (fun k : ℕ => (k:ℝ) * pay b)
          (Fintype.card_filter_piFinset_eq_of_mem sets i hb)
  have hc : fs.card = (sets i).card * n := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hn₀ : n ≠ 0 := by
    intro H
    have J : 0 < fs.card := (Fintype.piFinset_nonempty.mpr hne).card_pos
    rw [hc,H,mul_zero] at J
    exact (Nat.lt_irrefl 0) J
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hn₀
  rw [hsum,hc,Nat.cast_mul]
  refine (div_eq_div_iff (mul_ne_zero hi hn) hi).mpr ?_
  ring

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s : Finset E}

/-- This finite sample space sees only the first matching. Each assignment
is an actual choice tuple, and repetitions of the resulting partition are
weighted with their true multiplicities. -/
def BlockerAssignment.allTieChoices (a : BlockerAssignment edges h s) :
    Finset (E → Option V) :=
  Fintype.piFinset (fun f => tieChoices edges (a.shortestTie f))

theorem BlockerAssignment.allTieChoices_nonempty (a : BlockerAssignment edges h s) :
    a.allTieChoices.Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ => ⟨none, by simp [tieChoices]⟩

theorem ordinary_given_S_mean (a : BlockerAssignment edges h s) (e : E) :
    (∑ c ∈ a.allTieChoices, ordinaryOneChoice a e (c (a.pivot e))) /
      (a.allTieChoices.card:ℝ) = ordinaryChoiceMean a e :=
  uniform_pi_mean_eval _ (fun _ => ⟨none,by simp [tieChoices]⟩) _ _

/-- Given any second matching T, conditional expectation over the first
partition accumulates precisely the single-edge means. -/
theorem ordinary_given_ST_sum (a : BlockerAssignment edges h s) (t : Finset E) :
    (∑ c ∈ a.allTieChoices, ∑ e ∈ t, ordinaryOneChoice a e (c (a.pivot e))) /
      (a.allTieChoices.card:ℝ) = ∑ e ∈ t, ordinaryChoiceMean a e := by
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  exact ordinary_given_S_mean a e

#print axioms uniform_pi_mean_eval
#print axioms ordinary_given_S_mean
#print axioms ordinary_given_ST_sum
end
end FKS
