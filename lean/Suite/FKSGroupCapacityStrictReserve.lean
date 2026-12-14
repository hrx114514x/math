import Suite.FKSGroupCapacitySeed
import Suite.FKSGroupCapacityReserve
import Suite.FKSRetainBudgetComplete

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 180000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Exact nonuniform rank discounts for finite labelled integer-capacity
hypergraphs, including singleton edges and parallel labels. -/
theorem capacity_FKS_with_singleton_reserve (ed : E→Finset V) (cap : V→ℕ) (x z : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed cap x)
    (hz : ∀ e,0≤z e ∧ z e≤1)
    (hzb : ∀ e,2≤(ed e).card→z e=x e)
    (hzS : ∀ v,
      let L := ∑ e ∈ incidentEdges (fun e : BigEdge ed => ed e.1) v,x e.1
      let B := ⌊L⌋₊
      (∑ e : OneEdge ed v,z e.1)≤(cap v:ℝ)-((B:ℝ)+2*(L-(B:ℝ))/3)) :
    ∃ Ω : Finset E→ℝ, CapacityLaw ed cap Ω ∧
      ∀ e,marginal Ω e=discount (ed e).card*z e := by
  classical
  let edB (e : BigEdge ed) := ed e.1
  let xB (e : BigEdge ed) := x e.1
  let L (v : V) := ∑ e ∈ incidentEdges edB v,xB e
  have hS (v : V) : L v + (∑ e : OneEdge ed v,x e.1)≤(cap v:ℝ) :=
    (capacity_load_split ed x hne v).le.trans (hx.2 v)
  have hL0 (v : V) : 0≤L v := Finset.sum_nonneg fun e _ => (hx.1 e.1).1
  have hLb (v : V) : L v≤(cap v:ℝ) := by
    have HS : 0≤∑ e : OneEdge ed v,x e.1 := Finset.sum_nonneg fun e _ => (hx.1 e.1).1
    linarith only [hS v,HS]
  let B (v : V) := ⌊L v⌋₊
  let u (v : V) := L v-(B v:ℝ)
  have hfrac (v : V) : B v≤cap v ∧ 0≤u v ∧ u v≤1 ∧ L v=(B v:ℝ)+u v :=
    capacity_fractional_part (L v) (hL0 v) (cap v) (hLb v)
  have hxB (e : BigEdge ed) : 0≤xB e ∧ xB e≤1 := hx.1 e.1
  have hr (e : BigEdge ed) : 2≤(edB e).card := e.2
  obtain ⟨S⟩ := capacity_actual_base_seed edB xB B u hxB hr
    (fun v => ⟨(hfrac v).2.1,(hfrac v).2.2.1⟩) (fun v => (hfrac v).2.2.2.le)
  letI : Fintype S.J := S.finite
  let deg (v : V) (j : S.J) := projectedDegree edB (S.base j) v
  have hbig (e : BigEdge ed) : (∑ j,if e∈S.base j then S.w j else 0)=discount (ed e.1).card*z e.1 := by
    rw [hzb e.1 e.2]
    exact S.marginals e
  have hrestore (v : V) : ∃ q : S.J→Finset (OneEdge ed v)→ℝ,
      (∀ j m,0≤q j m) ∧ (∀ j,(∑ m,q j m)=1) ∧
      (∀ j m,0<q j m→deg v j+m.card≤cap v) ∧
      ∀ e,(∑ j,S.w j*marginal (q j) e)=z e.1 := by
    have hU0 : 0≤u v := (hfrac v).2.1
    have hU1 : u v≤1 := (hfrac v).2.2.1
    have hh0 : 0≤2*u v/3 := div_nonneg (mul_nonneg (by norm_num) hU0) (by norm_num)
    have hh1 : 2*u v/3≤1 := calc
      2*u v/3 ≤ 2*(1:ℝ)/3 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hU1 (by norm_num)) (by norm_num)
      _ ≤ 1 := by norm_num
    exact conditional_singletons_from_fractional_reserve (E:=OneEdge ed v)
      S.w S.nonneg S.norm (S.unused v)
      (B v) (cap v) (hfrac v).1 (2*u v/3)
      hh0 hh1
      (deg v) (S.degree v) (S.degree_unused v) (S.zero_unused v) (S.unused_prob v) (fun e => z e.1)
      (fun e => hz e.1) (hzS v)
  choose q hq hq1 hfit hsingle using hrestore
  exact assemble_capacity_with_singletons ed cap z hne S.base S.w S.nonneg S.norm
    (fun j v => q v j) (fun j v => hq v j) (fun j v => hq1 v j)
    (fun j v => hfit v j) hbig hsingle

#print axioms capacity_FKS_with_singleton_reserve
end
end FKS
