import Suite.PartiteActualMinimalFailure

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def partiteOverlap (edges : E→Finset V) (e f : E) : ℝ :=
  ((edges e∩edges f).card:ℝ)

def partitePairReserve (edges : E→Finset V) (x : E→ℝ) (e f : E) : ℝ :=
  ((partiteDiscount (edges e).card-partiteDiscount (edges f).card)^2*x e*x f)/2

theorem partite_true_intersection_capacity_row (edges : E→Finset V) (x : E→ℝ)
    (hx : Feasible edges x) (e : E) :
    (∑ f,partiteOverlap edges e f*x f)≤((edges e).card:ℝ) := by
  classical
  calc
    _=∑ f,∑ v∈edges e,if v∈edges f then x f else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [←Finset.sum_filter]
      have Q : (edges e).filter (fun v=>v∈edges f)=edges e∩edges f := by
        ext v
        simp
      simp only [Q,partiteOverlap,Finset.sum_const,nsmul_eq_mul]
    _=∑ v∈edges e,∑ f,if v∈edges f then x f else 0 := Finset.sum_comm
    _≤∑ _v∈edges e,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      rw [←Finset.sum_filter]
      exact hx.2 v
    _=_ := by simp

theorem partite_rank_discount_exact (k : ℕ) (h : 4≤k) :
    (k:ℝ)*partiteDiscount k=1+partiteDiscount k := by
  have K : (4:ℝ)≤k := by exact_mod_cast h
  unfold partiteDiscount
  field_simp [show (k:ℝ)-1≠0 by linarith] <;> ring

/-- The literal symmetrized capacity energy in the original exchange
argument. The square difference is precisely half of the manuscript's
unordered reserve and vanishes exactly on equal ranks. -/
theorem partite_actual_global_energy_before_partition
    (edges : E→Finset V) (x : E→ℝ) (hx : Feasible edges x)
    (rank : ∀ e,4≤(edges e).card) :
    (∑ e,∑ f,partiteOverlap edges e f*
      (partiteTarget edges x e*partiteTarget edges x f+partitePairReserve edges x e f))≤
      (∑ e,partiteTarget edges x e)+(∑ e,partiteDiscount (edges e).card*partiteTarget edges x e) := by
  classical
  let g (e : E) := partiteDiscount (edges e).card
  let A (e f : E) := partiteOverlap edges e f*(g e)^2*x e*x f
  have hA : (∑ e,∑ f,A e f)≤∑ e,((edges e).card:ℝ)*g e^2*x e := by
    apply Finset.sum_le_sum
    intro e _
    have h := mul_le_mul_of_nonneg_left (partite_true_intersection_capacity_row edges x hx e)
      (show 0≤(g e)^2*x e by exact mul_nonneg (sq_nonneg _) (hx.1 e))
    calc
      _=(g e)^2*x e*(∑ f,partiteOverlap edges e f*x f) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        dsimp [A]
        ring
      _≤(g e)^2*x e*((edges e).card:ℝ) := h
      _=_ := by ring
  have swap : (∑ e,∑ f,A e f)=(∑ e,∑ f,A f e) := Finset.sum_comm
  have eq (e f : E) : partiteOverlap edges e f*(partiteTarget edges x e*partiteTarget edges x f+
      partitePairReserve edges x e f)=(A e f+A f e)/2 := by
    dsimp [partiteOverlap,partiteTarget,partitePairReserve,A,g]
    rw [Finset.inter_comm (edges f) (edges e)]
    ring
  have RHS (e : E) : ((edges e).card:ℝ)*g e^2*x e=
      partiteTarget edges x e+g e*partiteTarget edges x e := by
    have h := partite_rank_discount_exact (edges e).card (rank e)
    change ((edges e).card:ℝ)*g e=1+g e at h
    dsimp [partiteTarget]
    change ((edges e).card:ℝ)*g e^2*x e=g e*x e+g e*(g e*x e)
    calc
      _=(((edges e).card:ℝ)*g e)*(g e*x e) := by ring
      _=_ := by rw [h]; ring
  simp_rw [eq]
  simp only [←Finset.sum_div,Finset.sum_add_distrib]
  rw [←swap]
  have H : (∑ e,∑ f,A e f)+(∑ e,∑ f,A e f)=2*(∑ e,∑ f,A e f) := by ring
  rw [H]
  simp_rw [RHS,Finset.sum_add_distrib] at hA
  linarith only [hA]

#print axioms partite_true_intersection_capacity_row
#print axioms partite_actual_global_energy_before_partition
end
end FKS
