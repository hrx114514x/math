import Suite.PartiteActualPartitionEnergy
import Suite.PartiteFourTransversals

namespace FKS
open Set
open LeanSuite.PartiteVectorMoment (clique_four_exact_transversals)
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem partite_sum_actual_clique_attach {A M : Type} [DecidableEq A] [AddCommMonoid M]
    (Q : Finset A) (f : A→M) : (∑ i : {i // i∈Q},f i.1)=∑ i∈Q,f i := by
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach Q f

theorem partite_actual_second_moment_pair_identity
    (edges : E→Finset V) (Q : Finset E) (y : E→ℝ) :
    (∑ v, (∑ e∈Q,if v∈edges e then y e else 0)^2)-(∑ e∈Q,y e)^2=
      ∑ e∈Q,∑ f∈Q,(partiteOverlap edges e f-1)*y e*y f := by
  classical
  let w (v : V) (e : E) := if v∈edges e then y e else 0
  have row (e f : E) : (∑ v,w v e*w v f)=partiteOverlap edges e f*y e*y f := by
    calc
      _=∑ v,if v∈edges e∩edges f then y e*y f else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases E' : v∈edges e <;> by_cases F' : v∈edges f <;> simp [w,E',F']
      _=∑ v∈edges e∩edges f,y e*y f := by
        rw [←Finset.sum_filter]
        congr 1
        ext
        simp
      _=_ := by simp [partiteOverlap,nsmul_eq_mul,mul_assoc]
  have expand (S : Finset E) (z : E→ℝ) : (∑ e∈S,z e)^2=∑ e∈S,∑ f∈S,z e*z f := by
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  change (∑ v,(∑ e∈Q,w v e)^2)-(∑ e∈Q,y e)^2=_
  simp_rw [expand]
  have swap : (∑ v,∑ e∈Q,∑ f∈Q,w v e*w v f)=∑ e∈Q,∑ f∈Q,∑ v,w v e*w v f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    exact Finset.sum_comm
  rw [swap]
  simp_rw [row,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- The exact source clique estimate on a literal nonempty subset
of the original edge labels. All four transversals are selected
from the actual local incidence hypothesis on that clique. -/
theorem partite_actual_local_clique_deficit
    (edges : E→Finset V) (loc : PartiteFourLocal edges) (x : E→ℝ) (hx : Feasible edges x)
    (Q : Finset E) (Q0 : Q.Nonempty) (meet : ∀ e∈Q,∀ f∈Q,(edges e∩edges f).Nonempty) :
    (∑ e∈Q,partiteDiscount (edges e).card*partiteTarget edges x e)-
      (∑ e∈Q,∑ f∈Q,(partiteOverlap edges e f-1)*
        partiteTarget edges x e*partiteTarget edges x f)≤
      (1-(∑ e∈Q,partiteTarget edges x e))/3 := by
  classical
  let D := {e : E // e∈Q}
  let ed (e : D) := edges e.1
  let g (e : D) := partiteDiscount (ed e).card
  let xx (e : D) := x e.1
  obtain ⟨T,disjoint,geom⟩:=loc.2 Q Q0 meet
  have hit (i : Fin 4) (e : D) : ∃ v : V,ed e∩T i={v} :=
    Finset.card_eq_one.mp (geom i e.1 e.2)
  choose point geo using hit
  have g0 (e : D) : 0≤g e ∧ g e≤1/3 := by
    have R : (4:ℝ)≤(ed e).card := by exact_mod_cast loc.1 e.1
    refine ⟨(partite_discount_positive _ (loc.1 e.1)).le,?_⟩
    exact one_div_le_one_div_of_le (by norm_num) (show (3:ℝ)≤(ed e).card-1 by linarith)
  have cap (v : V) : (∑ e,if v∈ed e then xx e else 0)≤1 := by
    change (∑ e : D,if v∈edges e.1 then x e.1 else 0)≤1
    rw [partite_sum_actual_clique_attach Q (fun e=>if v∈edges e then x e else 0),←Finset.sum_filter]
    apply le_trans _ (hx.2 v)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _=>hx.1 e)
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  have denom (e : D) : (((ed e).card:ℝ)-1)*g e=1 := by
    have H : (4:ℝ)≤(ed e).card := by exact_mod_cast loc.1 e.1
    unfold g partiteDiscount
    field_simp [show ((ed e).card:ℝ)-1≠0 by linarith]
  have m (e f : D) : ∃ v∈ed e,v∈ed f := Finset.not_disjoint_iff.mp
    (meet e.1 e.2 f.1 f.2).not_disjoint
  have base := (clique_four_exact_transversals ed T point xx g
    (fun e=>hx.1 e.1) g0 cap denom m disjoint geo).2
  let y := partiteTarget edges x
  change (∑ e : D,partiteDiscount (edges e.1).card*y e.1)-
    ((∑ v,(∑ e : D,if v∈edges e.1 then y e.1 else 0)^2)-(∑ e : D,y e.1)^2)≤
      (1-(∑ e : D,y e.1))/3 at base
  have R (v : V) : (∑ e : D,if v∈edges e.1 then y e.1 else 0)=
      ∑ e∈Q,if v∈edges e then y e else 0 :=
    partite_sum_actual_clique_attach Q (fun e=>if v∈edges e then y e else 0)
  have GA : (∑ e : D,partiteDiscount (edges e.1).card*y e.1)=
      ∑ e∈Q,partiteDiscount (edges e).card*y e :=
    partite_sum_actual_clique_attach Q (fun e=>partiteDiscount (edges e).card*y e)
  have YA : (∑ e : D,y e.1)=∑ e∈Q,y e := partite_sum_actual_clique_attach Q y
  have VA : (∑ v,(∑ e : D,if v∈edges e.1 then y e.1 else 0)^2)=
      ∑ v,(∑ e∈Q,if v∈edges e then y e else 0)^2 := by
    apply Finset.sum_congr rfl
    intro v _
    rw [R v]
  rw [GA,VA,YA] at base
  rw [partite_actual_second_moment_pair_identity edges Q y] at base
  exact base

#print axioms partite_actual_local_clique_deficit
end
end FKS
