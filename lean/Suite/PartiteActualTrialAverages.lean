import Suite.PartiteActualTieDraw
import Suite.FKSPartitionUniform

namespace FKS
open scoped BigOperators
noncomputable section

/-- Uniform Cartesian draws project to uniform individual draws. This
proves exact finite marginals without assuming tie choices are independent
of anything dependent on the first matching. -/
theorem partite_uniform_dependent_pi_mean_eval {I : Type} {B : I→Type} [DecidableEq I] [Fintype I]
    [∀ i,DecidableEq (B i)] (sets : ∀ i,Finset (B i)) (hne : ∀ i, (sets i).Nonempty)
    (i : I) (pay : B i → ℝ) :
    (∑ f ∈ Fintype.piFinset sets, pay (f i)) / ((Fintype.piFinset sets).card:ℝ) =
      (∑ b ∈ sets i, pay b) / ((sets i).card:ℝ) := by
  classical
  let fs := Fintype.piFinset sets
  let n := ∏ j ∈ (Finset.univ : Finset I).erase i, (sets j).card
  have hi : ((sets i).card:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hne i).card_pos)
  have hmap (f : ∀ i,B i) (hf : f ∈ fs) : f i ∈ sets i := Fintype.mem_piFinset.mp hf i
  have hsum : ∑ f ∈ fs, pay (f i) = (n:ℝ)*(∑ b ∈ sets i, pay b) := by
    calc
      _ = ∑ b ∈ sets i, ∑ _f ∈ fs.filter (fun (f : ∀ i,B i) => f i = b), pay b :=
        (Finset.sum_fiberwise_of_maps_to' (g := fun (f : ∀ i,B i) => f i) hmap pay).symm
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

#print axioms partite_uniform_dependent_pi_mean_eval
end
end FKS
