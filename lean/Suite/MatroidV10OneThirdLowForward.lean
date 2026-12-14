import Suite.MatroidV10OneThirdSelect

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 50000
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C]

def oneThirdLow (r : C → Finset E → ℕ) (S P : Finset E)
    (kept : E → Option E) (e : E) : ℕ := by
  classical
  exact if (blockerColors r S e).card=1 ∧ (goodBlockingColors r P S e).Nonempty ∧ kept e=none then 1 else 0

def halfPriceLink (r : C → Finset E → ℕ) (q : E → ℝ) (P : Finset E) (e f : E) : Prop :=
  f∈P ∧ q e≤q f/2 ∧ ∃ c : C, r c {f}=1 ∧ r c {e}=1 ∧ r c {f,e}≤1

def halfPriceForwardFamily (r : C → Finset E → ℕ) (q : E → ℝ) (S P : Finset E) (e : E) : Finset E := by
  classical
  exact S.filter (fun f => halfPriceLink r q P e f)

/-- Charge every low omitted client once to the full forward incidence
    count, using its proved half-price simple pivot witness. -/
theorem one_third_low_forward
    (r : C → Finset E → ℕ) (q x : E → ℝ) (hx : ∀ e,0 ≤ x e)
    (S P : Finset E) (kept : E → Option E)
    (hOmit : ∀ e, e∉S → kept e=none → (blockerColors r S e).card=1 →
      (goodBlockingColors r P S e).Nonempty →
      ∃ f∈S∩P, q e≤q f/2 ∧ ∃ c, realParallel (r c) f e) :
    (∑ e ∈ Finset.univ \ S, x e*(oneThirdLow r S P kept e : ℝ)) ≤
      ∑ e : E, x e*((halfPriceForwardFamily r q S P e).card : ℝ) := by
  classical
  let F := halfPriceForwardFamily r q S P
  have hLocal (e : E) (he : e∈Finset.univ \ S) : oneThirdLow r S P kept e ≤ (F e).card := by
    by_cases h : (blockerColors r S e).card=1 ∧ (goodBlockingColors r P S e).Nonempty ∧ kept e=none
    · have hOne : oneThirdLow r S P kept e = 1 := if_pos h
      rw [hOne]
      obtain ⟨f,hf,hQ,hPar⟩ := hOmit e (Finset.mem_sdiff.mp he).2 h.2.2 h.1 h.2.1
      have hF : f ∈ F e := by
        unfold F halfPriceForwardFamily
        have hP' : halfPriceLink r q P e f := ⟨(Finset.mem_inter.mp hf).2,hQ,hPar⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hf).1,hP'⟩
      exact Finset.card_pos.mpr ⟨f,hF⟩
    · have h0 : oneThirdLow r S P kept e = 0 := if_neg h
      exact h0 ▸ Nat.zero_le _
  have hcast (e : E) (he : e∈Finset.univ \ S) :
      (oneThirdLow r S P kept e : ℝ) ≤ ((F e).card : ℝ) := by exact_mod_cast hLocal e he
  have hSum : (∑ e ∈ Finset.univ \ S,x e*(oneThirdLow r S P kept e : ℝ)) ≤
      ∑ e ∈ Finset.univ \ S, x e*((F e).card : ℝ) :=
    Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hcast e he) (hx e))
  exact hSum.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun e _ _ => mul_nonneg (hx e) (Nat.cast_nonneg _)))

#print axioms one_third_low_forward
end
end MatroidBounds
