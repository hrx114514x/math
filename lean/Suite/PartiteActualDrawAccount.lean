import Suite.PartiteActualTieExpectedCost
import Suite.PartiteActualCliqueFiber

namespace FKS
open Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype P] [DecidableEq P]
variable {edges : E→Finset V} {h : E→ℝ} {s : Finset E}

def partiteFiber (color : E→P) (c : P) : Finset E := Finset.univ.filter (fun e=>color e=c)

def partiteFiberDeficit (edges : E→Finset V) (y : E→ℝ) (Q : Finset E) : ℝ :=
  (∑ e∈Q,partiteDiscount (edges e).card*y e)-
    (∑ e∈Q,∑ f∈Q,(partiteOverlap edges e f-1)*y e*y f)

theorem partite_fiber_sum (color : E→P) (f : E→ℝ) :
    (∑ c,∑ e∈partiteFiber color c,f e)=∑ e,f e := by
  exact Finset.sum_fiberwise_of_maps_to (g:=color) (fun e _=>Finset.mem_univ _) f

theorem partite_fiber_pair_sum (color : E→P) (f : E→E→ℝ) :
    (∑ c,∑ e∈partiteFiber color c,∑ j∈partiteFiber color c,f e j)=
      ∑ e,∑ j,if color e=color j then f e j else 0 := by
  classical
  calc
    _=∑ c,∑ e∈partiteFiber color c,∑ j∈partiteFiber color (color e),f e j := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro e he
      have eq : color e=c := (Finset.mem_filter.mp he).2
      rw [eq]
    _=∑ e,∑ j∈partiteFiber color (color e),f e j :=
      partite_fiber_sum color (fun e=>∑ j∈partiteFiber color (color e),f e j)
    _=_ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [partiteFiber,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      simp only [eq_comm]

theorem partite_decompose_partition_deficit (edges : E→Finset V) (y : E→ℝ) (color : E→P) :
    (∑ c,partiteFiberDeficit edges y (partiteFiber color c))=
      (∑ e,partiteDiscount (edges e).card*y e)-partitePartitionExcess edges y color := by
  unfold partiteFiberDeficit partitePartitionExcess
  rw [Finset.sum_sub_distrib,partite_fiber_sum,partite_fiber_pair_sum]

theorem partite_draw_fiber_left {A : BlockerAssignment edges h s}
    (p : PartiteTiePalette A) (t : PartiteTrial A) (e f : E) :
    e∈partiteFiber (partiteDrawLabel p t) (.inl f)↔
      partiteRetained p t e∧A.pivot e=f := by
  classical
  by_cases r : partiteRetained p t e <;>
    simp [partiteFiber,partiteDrawLabel,r]

theorem partite_draw_fiber_right {A : BlockerAssignment edges h s}
    (p : PartiteTiePalette A) (t : PartiteTrial A) (e f : E) :
    e∈partiteFiber (partiteDrawLabel p t) (.inr f)↔
      ¬partiteRetained p t e∧e=f := by
  classical
  by_cases r : partiteRetained p t e <;>
    simp [partiteFiber,partiteDrawLabel,r]

theorem partite_actual_draw_clique_account
    (loc : PartiteFourLocal edges) (x : E→ℝ) (hx : Feasible edges x)
    {A : BlockerAssignment edges h s} (p : PartiteTiePalette A) (t : PartiteTrial A)
    (he : ∀ e,(edges e).Nonempty) (hh : ∀ e,0<h e) (hs : MaximalWeight edges h s) :
    closedSurplus edges (partiteTarget edges x)+partiteMatchedReserve edges x≤
      ((s.card:ℝ)-(∑ e,partiteTarget edges x e))/3+
        ∑ e,partiteRawClientCost p t e*partiteTarget edges x e := by
  classical
  let y := partiteTarget edges x
  let c := partiteDrawLabel p t
  let W := partiteFiber c
  have hc := partite_actual_draw_partition p t he (fun e=>(hh e).le) hs
  have raw := partite_actual_global_partition_energy edges x hx loc.1 c hc
  rw [←partite_decompose_partition_deficit edges y c] at raw
  have left (f : E) : partiteFiberDeficit edges y (W (.inl f))≤
      if f∈s then (1-(∑ e∈W (.inl f),y e))/3 else 0 := by
    by_cases fs : f∈s
    · rw [if_pos fs]
      by_cases Q0 : (W (.inl f)).Nonempty
      · apply partite_actual_local_clique_deficit edges loc x hx _ Q0
        intro e he' j hj
        have E' : c e=.inl f := (Finset.mem_filter.mp he').2
        have J' : c j=.inl f := (Finset.mem_filter.mp hj).2
        exact hc e j (E'.trans J'.symm)
      · have eq := Finset.not_nonempty_iff_eq_empty.mp Q0
        rw [eq]
        norm_num [partiteFiberDeficit]
    · rw [if_neg fs]
      have Z : W (.inl f)=∅ := Finset.eq_empty_iff_forall_not_mem.mpr fun e eW=>by
        have hp := (partite_draw_fiber_left p t e f).1 eW
        exact fs (Finset.mem_filter.mp (hp.2 ▸ A.mem e)).1
      simp [partiteFiberDeficit,Z]
  have right (f : E) : partiteFiberDeficit edges y (W (.inr f))≤
      if partiteRetained p t f then 0 else partiteDiscount (edges f).card*y f := by
    by_cases R : partiteRetained p t f
    · rw [if_pos R]
      have Z : W (.inr f)=∅ := Finset.eq_empty_iff_forall_not_mem.mpr fun e eW=>by
        have hp := (partite_draw_fiber_right p t e f).1 eW
        exact hp.1 (hp.2.symm ▸ R)
      simp [partiteFiberDeficit,Z]
    · rw [if_neg R]
      have S : W (.inr f)={f} := by
        ext e
        rw [partite_draw_fiber_right,Finset.mem_singleton]
        exact ⟨And.right,fun q=>⟨q.symm ▸ R,q⟩⟩
      rw [S,partiteFiberDeficit,Finset.sum_singleton,Finset.sum_singleton,Finset.sum_singleton]
      have k : 1≤partiteOverlap edges f f := by
        apply partite_closed_overlap_positive
        have nn : (edges f∩edges f).Nonempty := by simpa only [Finset.inter_self] using he f
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nn.not_disjoint⟩
      have p0 : 0≤y f := mul_nonneg (partite_discount_positive _ (loc.1 f)).le (hx.1 f)
      exact sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr k) p0) p0)
  rw [Fintype.sum_sum_type] at raw
  have lu := Finset.sum_le_sum (fun e (_ : e∈Finset.univ)=>left e)
  have ru := Finset.sum_le_sum (fun e (_ : e∈Finset.univ)=>right e)
  have ML : (∑ f∈s,∑ e∈W (.inl f),y e)=∑ e,if partiteRetained p t e then y e else 0 := by
    have maps : ∀ e∈Finset.univ.filter (partiteRetained p t), A.pivot e∈s :=
      fun e _=>(Finset.mem_filter.mp (A.mem e)).1
    rw [←Finset.sum_filter,←Finset.sum_fiberwise_of_maps_to (g:=A.pivot) maps y]
    apply Finset.sum_congr rfl
    intro f _
    congr 1
    ext e
    change e∈partiteFiber (partiteDrawLabel p t) (.inl f) ↔ _
    simp only [partite_draw_fiber_left,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [←Finset.sum_filter] at lu
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at lu
  rw [←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul, mul_one,ML] at lu
  have rhs : ((∑ e,y e)-(∑ e,if partiteRetained p t e then y e else 0))/3+
      (∑ e,if partiteRetained p t e then 0 else partiteDiscount (edges e).card*y e)=
      ∑ e,partiteRawClientCost p t e*y e := by
    rw [←Finset.sum_sub_distrib,Finset.sum_div,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases R : partiteRetained p t e <;> simp [partiteRawClientCost,R] <;> ring
  change _≤_+∑ e,partiteRawClientCost p t e*y e
  linarith only [raw,lu,ru,rhs]

#print axioms partite_actual_draw_clique_account
end
end FKS
