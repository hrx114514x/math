import Suite.FKSPartitionRetained
import Suite.FKSOrdinaryCharges

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s : Finset E}

noncomputable def ordinaryOneChoice (a : BlockerAssignment edges h s) (e : E) (d : Option V) :
    ℝ := open Classical in
  let f := a.pivot e
  if 2*loss edges s h e < h f ∨
     (2*loss edges s h e = h f ∧ tieGroup edges (a.shortestTie f) e = d) then 0
  else 1/3+starSurcharge ((edges e).card:ℝ)

def ordinaryChoiceMean (a : BlockerAssignment edges h s) (e : E) : ℝ :=
  let cs := tieChoices edges (a.shortestTie (a.pivot e))
  (∑ d ∈ cs, ordinaryOneChoice a e d) / (cs.card:ℝ)

/-- Actual partition cost depends only on its assigned pivot's choice. -/
theorem ordinaryOneChoice_eq_partition (a : BlockerAssignment edges h s) (e : E)
    (c : E → Option V) :
    ordinaryOneChoice a e (c (a.pivot e)) =
      (open Classical in if a.retained c e then 0 else 1/3+starSurcharge ((edges e).card:ℝ)) := by simp [ordinaryOneChoice,BlockerAssignment.retained]

theorem tieGroup_mem_choices (edges : E → Finset V) (e₀ e : E) :
    tieGroup edges e₀ e ∈ tieChoices edges e₀ := by
  cases H : tieGroup edges e₀ e with
  | none => simp [tieChoices]
  | some v => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨v,(Finset.mem_inter.mp (tieGroup_some_point edges e₀ e v H)).1,rfl⟩)

theorem ordinary_means_strict (a : BlockerAssignment edges h s) (e : E)
    (hstrict : 2*loss edges s h e < h (a.pivot e)) :
    ordinaryChoiceMean a e = 0 := by
  simp [ordinaryChoiceMean,ordinaryOneChoice,hstrict]

theorem ordinary_means_rejected (a : BlockerAssignment edges h s) (e : E)
    (hstrict : h (a.pivot e) < 2*loss edges s h e) :
    ordinaryChoiceMean a e = 1/3+starSurcharge ((edges e).card:ℝ) := by
  simp only [ordinaryChoiceMean,ordinaryOneChoice,not_lt.mpr hstrict.le,
    hstrict.ne',false_and,or_false,if_false,Finset.sum_const,nsmul_eq_mul]
  have H : ((tieChoices edges (a.shortestTie (a.pivot e))).card : ℝ) ≠ 0 := by
    rw [tieChoices_card]
    positivity
  field_simp <;> ring

/-- With a tie, the exact rejection fraction equals r/(r+1), where r is
the shortest tied edge rank at the assigned pivot. Empty groups count. -/
theorem ordinary_means_tied_exact (a : BlockerAssignment edges h s) (e : E)
    (htie : 2*loss edges s h e = h (a.pivot e)) :
    ordinaryChoiceMean a e = (1/3+starSurcharge ((edges e).card:ℝ)) *
      (((edges (a.shortestTie (a.pivot e))).card:ℝ) /
       (((edges (a.shortestTie (a.pivot e))).card:ℝ) + 1)) := by
  classical
  let e₀ := a.shortestTie (a.pivot e)
  let cs := tieChoices edges e₀
  let d := tieGroup edges e₀ e
  let cost : ℝ := 1/3+starSurcharge ((edges e).card:ℝ)
  have hd : d ∈ cs := tieGroup_mem_choices edges e₀ e
  have Hsum : ∑ b ∈ cs, ordinaryOneChoice a e b =
      ((cs.erase d).card:ℝ) * cost := by
    rw [← Finset.sum_erase_add _ _ hd]
    have hc : ordinaryOneChoice a e d = 0 := by simp [ordinaryOneChoice,htie,d,e₀]
    rw [hc,add_zero]
    calc
      _ = ∑ b ∈ cs.erase d, cost := by
        apply Finset.sum_congr rfl
        intro b hb
        have hn : d ≠ b := (Finset.mem_erase.mp hb).1.symm
        simpa [ordinaryOneChoice,htie,show tieGroup edges (a.shortestTie (a.pivot e)) e ≠ b from hn,cost]
      _ = _ := by simp [nsmul_eq_mul]
  have He : (cs.erase d).card = (edges e₀).card := by
    rw [Finset.card_erase_of_mem hd]
    simp [cs,tieChoices_card]
  change (∑ b ∈ cs, ordinaryOneChoice a e b) / (cs.card:ℝ) = _
  rw [Hsum,He,show cs.card = (edges e₀).card+1 from tieChoices_card edges e₀]
  push_cast
  ring

/-- The manuscript's 13/28 upper bound applies to the actual uniform
partition rather than only the abstract scalar expression. -/
theorem ordinary_means_tied_cap (a : BlockerAssignment edges h s) (e : E)
    (hrank : 2 ≤ (edges e).card) (htie : 2*loss edges s h e = h (a.pivot e)) :
    ordinaryChoiceMean a e ≤ 13/28 := by
  let i := (edges e).card
  let r := (edges (a.shortestTie (a.pivot e))).card
  have H := (a.shortestTie_spec e (a.pivot e)
    ((a.mem_tieClients e (a.pivot e)).mpr ⟨rfl,htie⟩)).2
  have H' : (r:ℝ) ≤ i := by exact_mod_cast H
  have Hrat : (r:ℝ)/(r+1) ≤ (i:ℝ)/(i+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [H']
  have hi : (2:ℝ) ≤ i := by exact_mod_cast hrank
  have hc : 0 ≤ 1/3+starSurcharge (i:ℝ) := by
    have H := star_surcharge_nonneg (t := (i:ℝ)) (by linarith only [hi])
    linarith
  rw [ordinary_means_tied_exact a e htie]
  exact (mul_le_mul_of_nonneg_left Hrat hc).trans (tied_cost_at_most _ hrank)

#print axioms ordinary_means_strict
#print axioms ordinary_means_rejected
#print axioms ordinary_means_tied_exact
#print axioms ordinary_means_tied_cap
end
end FKS
