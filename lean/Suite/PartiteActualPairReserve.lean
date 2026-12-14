import Suite.PartiteActualComponentCosts
import Suite.PartiteActualDrawAccount

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {edges : E→Finset V} {h : E→ℝ} {s t : Finset E}

theorem partite_link_reserve_symm (edges : E→Finset V) (e f : E) :
    partiteLinkReserve edges e f = partiteLinkReserve edges f e := by
  unfold partiteLinkReserve
  ring

theorem partite_link_reserve_exact (edges : E→Finset V)
    (rank : ∀ e,4≤(edges e).card) (e f : E) :
    partiteLinkReserve edges e f =
      (partiteDiscount (edges e).card-partiteDiscount (edges f).card)^2 /
        (partiteDiscount (edges e).card*partiteDiscount (edges f).card) := by
  have E := (partite_discount_positive _ (rank e)).ne'
  have F := (partite_discount_positive _ (rank f)).ne'
  unfold partiteLinkReserve
  field_simp [E,F] <;> ring

theorem partite_link_reserve_nonneg (edges : E→Finset V)
    (rank : ∀ e,4≤(edges e).card) (e f : E) :
    0≤partiteLinkReserve edges e f := by
  rw [partite_link_reserve_exact edges rank e f]
  exact div_nonneg (sq_nonneg _) (mul_pos (partite_discount_positive _ (rank e))
    (partite_discount_positive _ (rank f))).le

def partiteArcReserve (edges : E→Finset V) (e f : E) : ℝ :=
  touchReal edges e f * partiteLinkReserve edges e f

def partiteDebitArc (B : BlockerAssignment edges h t) (e f : E) : ℝ :=
  if B.pivot e=f then partiteDebit B e else 0

theorem partite_debit_arc_sum (B : BlockerAssignment edges h t) (e : E) :
    (∑ f∈t,partiteDebitArc B e f)=partiteDebit B e := by
  classical
  rw [Finset.sum_eq_single (B.pivot e)]
  · simp [partiteDebitArc]
  · intro f _ ne
    simp [partiteDebitArc,Ne.symm ne]
  · exact fun hf=>False.elim (hf (Finset.mem_filter.mp (B.mem e)).1)

theorem partite_debit_arc_pair (A : BlockerAssignment edges h s)
    (B : BlockerAssignment edges h t) (rank : ∀ e,4≤(edges e).card) (e f : E) :
    partiteDebitArc B e f+partiteDebitArc A f e≤partiteArcReserve edges e f := by
  classical
  have Z : 0≤partiteArcReserve edges e f := by
    unfold partiteArcReserve
    apply mul_nonneg _ (partite_link_reserve_nonneg edges rank e f)
    unfold touchReal
    split <;> norm_num
  have formula (u v : E) (m : Finset E) (C : BlockerAssignment edges h m) :
      partiteDebitArc C u v =
      if C.pivot u=v ∧ (edges u).card=4 ∧ 5≤(edges v).card ∧
          2*loss edges m h u=h v then 1/30 else 0 := by
    unfold partiteDebitArc partiteDebit
    by_cases P : C.pivot u=v <;> simp only [P,true_and,false_and,if_false,if_true]
  rw [formula e f t B,formula f e s A]
  split
  next P =>
    obtain ⟨eq,er,fr,_⟩:=P
    have f4 : (edges f).card≠4 := by omega
    have H : ¬Disjoint (edges e) (edges f) := eq ▸ (Finset.mem_filter.mp (B.mem e)).2
    simp only [f4,false_and,and_false,if_false,add_zero,partiteArcReserve,touchReal,if_neg H,one_mul]
    have R := partite_rank_four_link_reserve edges e f er fr
    linarith only [R]
  next =>
    split
    next Q =>
      obtain ⟨eq,fr,er,_⟩:=Q
      have H : ¬Disjoint (edges e) (edges f) :=
        fun d=>(eq ▸ (Finset.mem_filter.mp (A.mem f)).2) d.symm
      simp only [zero_add,partiteArcReserve,touchReal,if_neg H,one_mul]
      have R := partite_rank_four_link_reserve edges f e fr er
      rw [partite_link_reserve_symm edges f e] at R
      linarith only [R]
    next => simpa only [zero_add] using Z

theorem partite_actual_pair_raw_minus_reserve
    (A : BlockerAssignment edges h s) (B : BlockerAssignment edges h t)
    (pA : PartiteTiePalette A) (pB : PartiteTiePalette B)
    (he : ∀ e,(edges e).Nonempty) (hh : ∀ e,0<h e) (rank : ∀ e,4≤(edges e).card)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t) :
    (∑ e∈s,partiteExpectedClientCost pB e)+(∑ f∈t,partiteExpectedClientCost pA f)-
      (∑ e∈s,∑ f∈t,partiteArcReserve edges e f)≤netLinkBudget edges s t := by
  have H := partite_actual_pair_adjusted_budget A B pA pB he hh rank hs ht
  simp only [partiteAdjustedCost,Finset.sum_sub_distrib] at H
  have H' := Finset.sum_le_sum (s:=s) (fun e (_ : e∈s)=>
    Finset.sum_le_sum (s:=t) (fun f (_ : f∈t)=>partite_debit_arc_pair A B rank e f))
  simp_rw [Finset.sum_add_distrib,partite_debit_arc_sum] at H'
  rw [Finset.sum_comm (s:=s) (t:=t) (f:=fun e f=>partiteDebitArc A f e)] at H'
  simp_rw [partite_debit_arc_sum] at H'
  linarith only [H,H']

theorem partite_ordered_reserve_exact (edges : E→Finset V)
    (rank : ∀ e,4≤(edges e).card) (x : E→ℝ) :
    (∑ e,∑ f,partiteTarget edges x e*partiteTarget edges x f*partiteArcReserve edges e f)=
      2*partiteMatchedReserve edges x := by
  classical
  unfold partiteMatchedReserve
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [closedNeighbors,blockers,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases D : Disjoint (edges e) (edges f)
  · simp [D,partiteArcReserve,touchReal]
  · simp only [if_neg D,D,not_false_eq_true,if_true,partiteArcReserve,touchReal,one_mul]
    rw [partite_link_reserve_exact edges rank e f]
    have E := (partite_discount_positive _ (rank e)).ne'
    have F := (partite_discount_positive _ (rank f)).ne'
    unfold partiteTarget partitePairReserve
    field_simp [E,F] <;> ring

theorem partite_matched_reserve_nonneg (edges : E→Finset V) (x : E→ℝ)
    (X : ∀ e,0≤x e) : 0≤partiteMatchedReserve edges x := by
  apply Finset.sum_nonneg
  intro e _
  apply Finset.sum_nonneg
  intro f _
  unfold partitePairReserve
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (X e)) (X f)) (by norm_num)

#print axioms partite_actual_pair_raw_minus_reserve
#print axioms partite_ordered_reserve_exact
end
end FKS
