import Suite.FKSExchange

open scoped BigOperators
namespace LeanSuite.PartiteVectorMoment
open FKS

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- No matching of three tied clients assigned to a common positive
pivot. This applies to every finite subset of ties simultaneously. -/
theorem tied_matching_card_le_two (edges : E → Finset V) (h : E → ℝ)
    (s i : Finset E) (f : E)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e) (hfpos : 0 < h f)
    (hs : MaximalWeight edges h s) (hi : Matching edges i)
    (hb : ∀ e ∈ i, f ∈ blockers edges s e)
    (ht : ∀ e ∈ i, 2 * loss edges s h e = h f) :
    i.card ≤ 2 := by
  by_contra! hc
  have hin : i.Nonempty := Finset.card_pos.mp (by omega)
  have q := shared_blocker_clients edges h s i f hedge hh hs hi hin hb
  have eq : (∑ e ∈ i, (h f - loss edges s h e)) = (i.card : ℝ)*(h f/2) := by
    calc
      _ = ∑ _e ∈ i, (h f/2) := by
        apply Finset.sum_congr rfl
        intro e he
        linarith only [ht e he]
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [eq] at q
  have hh3 : (3:ℝ) ≤ i.card := by exact_mod_cast (show 3 ≤ i.card by omega)
  nlinarith only [q, mul_le_mul_of_nonneg_right hh3 (show 0 ≤ h f/2 by positivity), hfpos]

/-- The ties avoiding any chosen tie are a clique. This is the extra
group in the rank-r+1 partition; no size/uniformity assumption is needed. -/
theorem ties_avoiding_tie_meet (edges : E → Finset V) (h : E → ℝ)
    (s : Finset E) (f r a b : E)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e) (hfpos : 0 < h f)
    (hs : MaximalWeight edges h s)
    (hc : ∀ e ∈ ({r, a, b} : Finset E), f ∈ blockers edges s e)
    (ht : ∀ e ∈ ({r, a, b} : Finset E), 2 * loss edges s h e = h f)
    (har : Disjoint (edges r) (edges a)) (hbr : Disjoint (edges r) (edges b)) :
    ¬ Disjoint (edges a) (edges b) := by
  intro hab
  have neq (u v : E) (hd : Disjoint (edges u) (edges v)) : u ≠ v := by
    intro he
    subst v
    obtain ⟨w,hw⟩ := hedge u
    exact Finset.disjoint_left.mp hd hw hw
  have hra := neq r a har
  have hrb := neq r b hbr
  have hab' := neq a b hab
  let i : Finset E := {r,a,b}
  have h3 : i.card = 3 := by simp [i, hra, hrb, hab']
  have hi : Matching edges i := by
    intro u hu v hv hne
    simp only [i, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · contradiction
    · exact har
    · exact hbr
    · exact har.symm
    · contradiction
    · exact hab
    · exact hbr.symm
    · exact hab.symm
    · contradiction
  have h2 := tied_matching_card_le_two edges h s i f hedge hh hfpos hs hi hc ht
  omega

/-- Exact reserve on a link from rank four to rank at least five, for
the partite scaling g_i=1/(i-1). -/
theorem rank_four_reserve (j : ℝ) (hj : 5 ≤ j) :
    (1/(4-1))/(1/(j-1)) + (1/(j-1))/(1/(4-1)) - 2 ≥ 1/12 := by
  have ha : 0 < j-1 := by linarith
  have h : (1/(4-1))/(1/(j-1)) + (1/(j-1))/(1/(4-1)) - 2 =
      (j-4)^2/(3*(j-1)) := by
    field_simp [ha.ne'] <;> ring
  rw [h]
  apply (le_div_iff₀ (mul_pos (by norm_num) ha)).mpr
  have hb : 0 ≤ 4*j-13 := by linarith
  nlinarith only [mul_nonneg (show 0 ≤ j-5 by linarith) hb]

theorem rank_four_tied_after_debit :
    ((1/3+1/(4-1))*(4/5) : ℝ) - 1/30 = 1/2 := by norm_num

#print axioms tied_matching_card_le_two
#print axioms ties_avoiding_tie_meet
#print axioms rank_four_reserve
#print axioms rank_four_tied_after_debit
end LeanSuite.PartiteVectorMoment
