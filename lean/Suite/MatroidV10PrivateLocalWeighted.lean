import Suite.MatroidV10PrivateHalfOptimum
import Suite.MatroidV10PrivateHalfIncidence

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E V C : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C]

/-- Local weighted §5 estimate, once the compatibility-price constraints
    from the simultaneous insertion step are known. It constructs the
    actual optimum, the unit/half-price families, and applies the fully
    checked incidence inequality. -/
theorem private_local_weighted_compatible_bound
    (ed : E → Finset V) (color : V → C) (d : ℕ) (hd : 0<d)
    (hMatch : ∀ e c,∃! v,v∈ed e ∧ color v=c)
    (hK : ∀ e,(ed e).card=d+1)
    (x : E → ℝ) (hx : ∀ e,0<x e)
    (hCap : ∀ v,rankLoad x (Finset.univ.filter (fun e => v∈ed e))≤1)
    (unit : Finset E) (hY : 2<rankLoad x unit)
    (p : E → ℝ) (hp : p∈privatePriceFeasible (fun e f => Disjoint (ed e) (ed f)) unit) :
    Critical.objective x p≤d := by
  classical
  have hNon (e : E) : ¬Disjoint (ed e) (ed e) := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(ed e).card by rw [hK]; omega)
    exact fun h => Finset.disjoint_left.mp h hv hv
  obtain ⟨z,hz,hValues,hM⟩ := private_price_half_integral_optimum
    (fun e f => Disjoint (ed e) (ed f)) hNon unit x p hp
  let Q := (Finset.univ : Finset E).filter (fun e => z e=1)
  let B := (Finset.univ : Finset E).filter (fun e => z e=1/2)
  have hD : Disjoint Q B := by
    apply Finset.disjoint_left.mpr
    intro e he hB
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := (Finset.mem_filter.mp hB).2
    linarith only [h1,h2]
  have hInt (e : E) (he : e∈Q) (f : E) (hf : f∈Q∪B) : ∃ v,v∈ed e ∧ v∈ed f := by
    apply Finset.not_disjoint_iff.mp
    intro hd
    have hE : z e=1 := (Finset.mem_filter.mp he).2
    have hPair := hz.2.2 e f hd
    rcases Finset.mem_union.mp hf with h|h
    · have hF := (Finset.mem_filter.mp h).2
      linarith only [hE,hF,hPair]
    · have hF := (Finset.mem_filter.mp h).2
      linarith only [hE,hF,hPair]
  have hSub : unit⊆Q := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.2.1 e he⟩
  have hQL : 2<rankLoad x Q := hY.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => (hx e).le))
  have hZ := private_unit_half_group_incidence_bound Q B hD ed color d hd x (fun e _ => hx e)
    (fun e _ => (hx e).le) (fun e _ => hMatch e) (fun e _ => hK e) hInt
    (fun v => (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩) (fun e _ _ => (hx e).le)).trans (hCap v)) hQL
  have hEq : Critical.objective x z=rankLoad x Q+rankLoad x B/2 := by
    unfold Critical.objective rankLoad Q B
    rw [Finset.sum_div]
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rcases hValues e with h|h|h <;> rw [h] <;> norm_num <;> ring
  exact (hM p hp).trans (hEq.trans_le hZ)

#print axioms private_local_weighted_compatible_bound
end
end MatroidBounds
