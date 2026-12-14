import Suite.PartiteActualGlobalEnergy
import Suite.FKSPartitionRetained

namespace FKS
open Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq P]

def partiteMatchedReserve (edges : E→Finset V) (x : E→ℝ) : ℝ :=
  ∑ e,∑ f∈closedNeighbors edges e,partitePairReserve edges x e f

def partitePartitionExcess (edges : E→Finset V) (y : E→ℝ) (color : E→P) : ℝ :=
  ∑ e,∑ f,if color e=color f then (partiteOverlap edges e f-1)*y e*y f else 0

theorem partite_closed_overlap_positive (edges : E→Finset V) (e f : E)
    (h : f∈closedNeighbors edges e) : 1≤partiteOverlap edges e f := by
  have d : ¬Disjoint (edges e) (edges f) := (Finset.mem_filter.mp h).2
  have H := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp d)
  unfold partiteOverlap
  exact_mod_cast (show 1≤(edges e∩edges f).card by omega)

/-- The exact ordered reserve version of the exchange budget after a
real partition into cliques. It applies to the actual partite target. -/
theorem partite_actual_global_partition_energy
    (edges : E→Finset V) (x : E→ℝ) (hx : Feasible edges x)
    (rank : ∀ e,4≤(edges e).card)
    (color : E→P) (hc : CliquePartition edges color) :
    closedSurplus edges (partiteTarget edges x)+partiteMatchedReserve edges x≤
      (∑ e,partiteDiscount (edges e).card*partiteTarget edges x e)-
        partitePartitionExcess edges (partiteTarget edges x) color := by
  classical
  let y := partiteTarget edges x
  let R := partitePairReserve edges x
  let C (e f : E) := (if f∈closedNeighbors edges e then y e*y f+R e f else 0)+
    (if color e=color f then (partiteOverlap edges e f-1)*y e*y f else 0)
  have y0 (e : E) : 0≤y e := mul_nonneg (partite_discount_positive _ (rank e)).le (hx.1 e)
  have r0 (e f : E) : 0≤R e f := by
    dsimp [R,partitePairReserve]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hx.1 e)) (hx.1 f)) (by norm_num)
  have k0 (e f : E) : 0≤partiteOverlap edges e f := by unfold partiteOverlap; positivity
  have point (e f : E) :
      C e f≤partiteOverlap edges e f*(y e*y f+R e f) := by
    have yy := mul_nonneg (y0 e) (y0 f)
    have rr := r0 e f
    dsimp only [C]
    by_cases hn : f∈closedNeighbors edges e
    · have h := partite_closed_overlap_positive edges e f hn
      have big := mul_le_mul_of_nonneg_right h (add_nonneg yy rr)
      simp only [if_pos hn]
      by_cases HH : color e=color f
      · rw [if_pos HH]
        have a := mul_le_mul_of_nonneg_right h rr
        nlinarith only [a]
      · simpa only [if_neg HH,add_zero,one_mul] using big
    · have hne : color e≠color f := fun eq=>hn
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc e f eq).not_disjoint⟩)
      simpa only [if_neg hn,if_neg hne,add_zero] using
        mul_nonneg (k0 e f) (add_nonneg yy rr)
  have P := Finset.sum_le_sum (fun e (_ : e∈Finset.univ)=>Finset.sum_le_sum
    (fun f (_ : f∈Finset.univ)=>point e f))
  have bound := P.trans (partite_actual_global_energy_before_partition edges x hx rank)
  have eq : (∑ e,∑ f,C e f)=closedSurplus edges y+(∑ e,y e)+
      partiteMatchedReserve edges x+partitePartitionExcess edges y color := by
    have e2 (e : E) : (Finset.univ.filter (fun f=>f∈closedNeighbors edges e))=
        closedNeighbors edges e := by ext f; simp
    have row (e : E) : (∑ f,C e f)=y e*(∑ f∈closedNeighbors edges e,y f)+
        (∑ f∈closedNeighbors edges e,R e f)+
        (∑ f,if color e=color f then (partiteOverlap edges e f-1)*y e*y f else 0) := by
      dsimp only [C]
      rw [Finset.sum_add_distrib,←Finset.sum_filter,e2,Finset.sum_add_distrib,Finset.mul_sum]
    simp_rw [row,Finset.sum_add_distrib]
    change (∑ e,y e*(∑ f∈closedNeighbors edges e,y f))+
      partiteMatchedReserve edges x+partitePartitionExcess edges y color=_
    unfold closedSurplus
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
    ring
  rw [eq] at bound
  change closedSurplus edges y+partiteMatchedReserve edges x≤_
  linarith only [bound]

#print axioms partite_actual_global_partition_energy
end
end FKS
