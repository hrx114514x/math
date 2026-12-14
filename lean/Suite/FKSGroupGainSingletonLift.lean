import Suite.FKSGroupGainSingletonDelete
import Suite.FKSGroupCapacityOriginFull

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3100000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_unit_extend_nonsingletons (ed : E→Finset V) (x g : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hg : ∀ e,0≤g e ∧ g e≤1) (hg1 : ∀ e,(ed e).card=1 → g e=1)
    (p : Finset (BigEdge ed)→ℝ) (hp : Law (fun e : BigEdge ed=>ed e.1) p)
    (hM : ∀ e : BigEdge ed,marginal p e=g e.1*x e.1) :
    ∃ r,Law ed r ∧ ∀ e,marginal r e=g e*x e := by
  classical
  let B := BigEdge ed
  let ed' (e : B) := ed e.1
  let J := {m : Finset B // 0<p m}
  let base (j : J) := j.1
  let w (j : J) := p j.1
  have hs (F : Finset B→ℝ) : (∑ j : J,w j*F (base j))=∑ m,p m*F m := by
    unfold w base
    rw [← Finset.sum_subtype (Finset.univ.filter (fun m=>0<p m)) (fun _=>by simp) (fun m=>p m*F m),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases H : 0<p m
    · simp [H]
    · have E : p m=0 := le_antisymm (le_of_not_gt H) (hp.1 m)
      simp [H,E]
  have hw (j : J) : 0<w j := j.2
  have hw1 : (∑ j,w j)=1 := by simpa using (hs (fun _=>1)).trans (by simpa using hp.2.1)
  have hBig (e : B) : (∑ j,if e∈base j then w j else 0)=g e.1*x e.1 := by
    have E := hs (fun m=>if e∈m then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at E
    exact E.trans (hM e)
  let d (v : V) (j : J) := projectedDegree ed' (base j) v
  have hd (v : V) (j : J) : d v j≤1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    by_cases H : e=f
    · exact H
    · exact False.elim (Finset.disjoint_left.mp
        (hp.2.2 (base j) j.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 H)
        (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2)
  let u (v : V) := ∑ j,if d v j=0 then 0 else w j
  have hU (v : V) : 0≤u v ∧ u v≤1 := by
    refine ⟨Finset.sum_nonneg (fun j _=>by split <;> simp [(hw j).le]),?_⟩
    rw [← hw1]
    exact Finset.sum_le_sum (fun j _=>by split <;> simp [(hw j).le])
  have hBudget (v : V) : u v≤∑ e∈incidentEdges ed' v,x e.1 := by
    have hu : u v=∑ j,w j*(d v j:ℝ) := by
      unfold u
      apply Finset.sum_congr rfl
      intro j _
      by_cases H : d v j=0
      · simp [H]
      · have HH : d v j=1 := by have := hd v j; omega
        simp [H,HH]
    rw [hu]
    have heq (j : J) : (d v j:ℝ)=∑ e∈incidentEdges ed' v,if e∈base j then (1:ℝ) else 0 := by
      rw [Finset.sum_boole]
      unfold d projectedDegree
      have H : ((base j).filter (fun e=>v∈ed' e)) =
          (incidentEdges ed' v).filter (fun e=>e∈base j) := by ext e; simp [incidentEdges,and_comm]
      rw [H]
    simp_rw [heq,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_ite,mul_one,mul_zero,hBig]
    exact Finset.sum_le_sum (fun e _=>mul_le_of_le_one_left (hx.1 e.1) (hg e.1).2)
  have HQ (v : V) : ∃ q : J→Finset (OneEdge ed v)→ℝ,
    (∀ j m,0≤q j m) ∧ (∀ j,(∑ m,q j m)=1) ∧
    (∀ j m,0<q j m→d v j+m.card≤1) ∧
    ∀ e,(∑ j,w j*marginal (q j) e)=x e.1 := by
    have Hx : (∑ e : OneEdge ed v,x e.1)≤1-((0:ℝ)+u v) := by
      have H := (capacity_load_split ed x hne v).le.trans (hx.2 v)
      linarith only [H,hBudget v]
    have H_unused : 1-u v≤∑ i,if d v i=0 then w i else 0 := by
      have HE : u v+(∑ i,if d v i=0 then w i else 0)=1 := by
        unfold u
        rw [← Finset.sum_add_distrib,← hw1]
        exact Finset.sum_congr rfl (fun i _=>by split <;> simp_all)
      linarith only [HE]
    have H0 (H : u v=0) (i : J) : d v i=0 := by
      by_cases Hi : d v i=0
      · exact Hi
      · have HH := Finset.single_le_sum (f:=fun j=>if d v j=0 then 0 else w j)
          (fun j _=>by dsimp only; split <;> simp [(hw j).le]) (Finset.mem_univ i)
        change (if d v i=0 then 0 else w i)≤u v at HH
        rw [if_neg Hi,H] at HH
        exact ((not_le_of_gt (hw i)) HH).elim
    exact conditional_singletons_from_fractional_reserve (E:=OneEdge ed v) w (fun i=>(hw i).le) hw1 (fun i=>d v i=0)
      0 1 (by decide) (u v) (hU v).1 (hU v).2 (d v) (hd v) (fun _ H=>H.le)
      H0 H_unused (fun e=>x e.1) (fun e=>⟨hx.1 e.1,feasible_coordinate_le_one ed hne x hx e.1⟩) (by simpa using Hx)
  choose q hq hq1 hfit hsMarg using HQ
  obtain ⟨r,hr,hRM⟩ := assemble_capacity_origin_with_singletons ed (fun _=>1) x g hg1 hne
    base w (fun i=>(hw i).le) hw1 (fun i v=>q v i) (fun i v=>hq v i) (fun i v=>hq1 v i)
    (fun i v=>hfit v i) hBig hsMarg
  refine ⟨r,⟨hr.1,hr.2.1,?_⟩,hRM⟩
  intro m hm e he f hf h
  apply Finset.disjoint_left.mpr
  intro v h₁ h₂
  exact h (Finset.card_le_one.mp (hr.2.2 m hm v) e (Finset.mem_filter.mpr ⟨he,h₁⟩)
    f (Finset.mem_filter.mpr ⟨hf,h₂⟩))

#print axioms gain_unit_extend_nonsingletons
end
end FKS
