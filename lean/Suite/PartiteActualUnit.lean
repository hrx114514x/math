import Suite.PartiteActualLawAverages
import Suite.PartiteActualPairReserve

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The original partite comparison with the true law, tie draws and
rank-dependent links. Reserve is paid only once per physical link. -/
theorem partite_actual_critical_comparison (edges : E→Finset V)
    (loc : PartiteFourLocal edges) (x : E→ℝ) (hx : Feasible edges x)
    (d : PartiteCriticalActualLaw edges (partiteTarget edges x)) :
    2*d.t*closedSurplus edges (partiteTarget edges x)≤
      ∑ s : Finset E,∑ t : Finset E,d.p s*d.p t*netLinkBudget edges s t := by
  classical
  let y := partiteTarget edges x
  let U := closedSurplus edges y
  let Q := partiteMatchedReserve edges x
  let J (s t : Finset E) := ∑ e∈s,∑ f∈t,partiteArcReserve edges e f
  have he (e : E) : (edges e).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<4) (loc.1 e))
  let assign (s : Finset E) (p : 0<d.p s) :=
    chooseBlockerAssignment edges d.w s he d.w_pos (d.optimal s p)
  let palette (s : Finset E) (p : 0<d.p s) : PartiteTiePalette (assign s p) :=
    Classical.choice (partite_actual_exists_tie_palette (assign s p) he d.w_pos (d.optimal s p))
  let c (s : Finset E) (e : E) :=
    if p : 0<d.p s then partiteExpectedClientCost (palette s p) e else 0
  let addCost (s t : Finset E) := (∑ e∈s,c t e)+(∑ e∈t,c s e)
  have B (s : Finset E) (p : 0<d.p s) : U+Q≤
      ((s.card:ℝ)-(∑ e,y e))/3+(∑ e,c s e*y e) := by
    simpa only [U,Q,y,c,dif_pos p] using
      partite_average_draw_clique_account loc x hx (palette s p) he d.w_pos (d.optimal s p)
  have M := partite_probability_draw_lower d.p c y d.t (U+Q) d.valid.1 d.valid.2.1
    d.t1.le (fun e=>(d.y_pos e).le) d.exact_marginals B
  have EB := partite_probability_row_mass d.p c y d.t d.exact_marginals
  change (∑ s : Finset E,∑ t : Finset E,d.p s*d.p t*addCost s t)=_ at EB
  have EJ : (∑ s : Finset E,∑ t : Finset E,d.p s*d.p t*J s t)=2*d.t^2*Q := by
    unfold J
    rw [expected_independent_links]
    simp only [d.exact_marginals]
    have q (e f : E) : d.t*y e*(d.t*y f)*partiteArcReserve edges e f=
      d.t^2*(y e*y f*partiteArcReserve edges e f) := by ring
    change (∑ e,∑ f,d.t*y e*(d.t*y f)*partiteArcReserve edges e f)=_
    simp_rw [q,←Finset.mul_sum]
    rw [show (∑ e,∑ f,y e*y f*partiteArcReserve edges e f)=2*Q from
      partite_ordered_reserve_exact edges loc.1 x]
    ring
  have W (s t : Finset E) : d.p s*d.p t*(addCost s t-J s t)≤
      d.p s*d.p t*netLinkBudget edges s t := by
    rcases (d.valid.1 s).lt_or_eq with ps|ps
    · rcases (d.valid.1 t).lt_or_eq with pt|pt
      · apply mul_le_mul_of_nonneg_left _ (mul_nonneg ps.le pt.le)
        simpa only [addCost,J,c,dif_pos ps,dif_pos pt] using
          partite_actual_pair_raw_minus_reserve (assign s ps) (assign t pt)
            (palette s ps) (palette t pt) he d.w_pos loc.1 (d.optimal s ps) (d.optimal t pt)
      · simp [←pt]
    · simp [←ps]
  have F := Finset.sum_le_sum (fun s (_ : s∈Finset.univ)=>Finset.sum_le_sum
    (fun t (_ : t∈Finset.univ)=>W s t))
  simp only [mul_sub,Finset.sum_sub_distrib,EB,EJ] at F
  have T := mul_le_mul_of_nonneg_left M (mul_nonneg (by norm_num : (0:ℝ)≤2) d.t0.le)
  have R := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) d.t0.le)
    (mul_nonneg (sub_nonneg.mpr d.t1.le) (partite_matched_reserve_nonneg edges x hx.1))
  change 2*d.t*U≤_
  change 0≤2*d.t*((1-d.t)*Q) at R
  nlinarith only [F,T,R]

/-- Actual unit-capacity theorem of the original partite manuscript. -/
theorem partite_actual_unit_four_local (edges : E→Finset V) (loc : PartiteFourLocal edges)
    (x : E→ℝ) (hx : Feasible edges x) : partiteTarget edges x∈LawHull edges := by
  classical
  by_contra fail
  obtain ⟨F,dc,ft,ed,loc',w,hx',⟨d⟩⟩:=
    partite_actual_minimum_failure edges loc x hx fail
  letI := dc
  letI := ft
  have B := partite_actual_critical_comparison ed loc' w hx' d
  rw [expected_pair_link_budget ed d.p d.valid.2.1,
    show marginal d.p=d.t•partiteTarget ed w from funext d.exact_marginals] at B
  exact critical_contradiction _ _ _ d.t0 d.t1 d.surplus_pos B d.surplus_strict

#print axioms partite_actual_critical_comparison
#print axioms partite_actual_unit_four_local
end
end FKS
