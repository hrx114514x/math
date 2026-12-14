import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Suite.FranklV10MaskedPriorityTheorem

namespace FranklV10MaskedPrioritySort
open Set Finset MeasureTheory Function
open scoped Classical
noncomputable section

def OrderOK {n : ℕ} (t : Fin n→ℝ) (e : Fin n≃Fin n) : Prop :=
  ∀ i j, i≤j → t (e i)≤t (e j)

theorem sorted_order_exists {n : ℕ} (t : Fin n→ℝ) : ∃ e : Fin n≃Fin n,OrderOK t e := by
  let key : ULift.{0} (Fin n) → ℝ ×ₗ Fin n := fun i => toLex (t i.down,i.down)
  have hkey : Injective key := by
    intro i j h
    apply ULift.ext
    exact congrArg (fun k : ℝ ×ₗ Fin n => (ofLex k).2) h
  let L : LinearOrder (ULift.{0} (Fin n)) := LinearOrder.lift' key hkey
  let e := @Fintype.orderIsoFinOfCardEq (ULift.{0} (Fin n)) L inferInstance n
    (by rw [Fintype.card_ulift,Fintype.card_fin])
  refine ⟨e.toEquiv.trans Equiv.ulift,?_⟩
  intro i j hij
  have hh : key (e i)≤key (e j) := (@OrderIso.le_iff_le (Fin n) (ULift.{0} (Fin n)) inferInstance L.toLE e i j).mpr hij
  change toLex (t (e i).down,(e i).down)≤toLex (t (e j).down,(e j).down) at hh
  rcases Prod.Lex.toLex_le_toLex.mp hh with h|⟨h,_⟩
  · exact h.le
  · exact h.le

def enumerate (n : ℕ) : (Fin n≃Fin n)≃Fin (Fintype.card (Fin n≃Fin n)) :=
  Fintype.equivFin (Fin n≃Fin n)

def admissibleCodes {n : ℕ} (t : Fin n→ℝ) : Finset (Fin (Fintype.card (Fin n≃Fin n))) :=
  Finset.univ.filter (fun k => OrderOK t ((enumerate n).symm k))

theorem codes_nonempty {n : ℕ} (t : Fin n→ℝ) : (admissibleCodes t).Nonempty := by
  obtain ⟨e,he⟩ := sorted_order_exists t
  exact ⟨enumerate n e,by simp [admissibleCodes,he]⟩

def priorityOrder {n : ℕ} (t : Fin n→ℝ) : Fin n≃Fin n :=
  (enumerate n).symm ((admissibleCodes t).min' (codes_nonempty t))

theorem priorityOrder_sorted {n : ℕ} (t : Fin n→ℝ) : OrderOK t (priorityOrder t) := by
  unfold priorityOrder
  have hm := (admissibleCodes t).min'_mem (codes_nonempty t)
  unfold admissibleCodes at hm
  exact (mem_filter.mp hm).2

theorem priorityOrder_fiber {n : ℕ} (t : Fin n→ℝ) (e : Fin n≃Fin n) :
    priorityOrder t=e ↔ OrderOK t e ∧
      ∀ j, j<enumerate n e → ¬OrderOK t ((enumerate n).symm j) := by
  constructor
  · intro h
    refine ⟨h ▸ priorityOrder_sorted t,?_⟩
    intro j hj hv
    have hmem : j∈admissibleCodes t := by
      unfold admissibleCodes
      exact mem_filter.mpr ⟨mem_univ _,hv⟩
    have hmin := (admissibleCodes t).min'_le _ hmem
    have hcode : (admissibleCodes t).min' (codes_nonempty t)=enumerate n e := by
      have hh := congrArg (enumerate n) h
      simpa only [priorityOrder,Equiv.apply_symm_apply] using hh
    rw [hcode] at hmin
    exact (not_le.mpr hj) hmin
  · rintro ⟨hOK,hno⟩
    have hmem : enumerate n e∈admissibleCodes t := by simp [admissibleCodes,hOK]
    have hmin := (admissibleCodes t).min'_le _ hmem
    have hmax : enumerate n e≤(admissibleCodes t).min' (codes_nonempty t) := by
      apply le_of_not_gt
      intro hlt
      exact hno _ hlt (priorityOrder_sorted t)
    unfold priorityOrder
    rw [le_antisymm hmin hmax,Equiv.symm_apply_apply]

theorem order_ok_measurable {n : ℕ} (e : Fin n≃Fin n) :
    MeasurableSet {t : Fin n→ℝ | OrderOK t e} := by
  have he : {t : Fin n→ℝ | OrderOK t e} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i≤j), {t | t (e i)≤t (e j)} := by
    ext t
    simp [OrderOK]
  rw [he]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
    measurableSet_le (measurable_pi_apply (e i)) (measurable_pi_apply (e j)))))

/-- The chosen sorted order of actual real priorities is measurable,
with a fixed finite tie breaker. No assumption about absence of ties
is needed for the construction. -/
theorem priorityOrder_measurable {n : ℕ} [MeasurableSpace (Fin n≃Fin n)] :
    Measurable (priorityOrder (n := n)) := by
  intro E _
  have he : priorityOrder ⁻¹' E = ⋃ e : E,{t | priorityOrder t=e.1} := by
    ext t
    simp only [Set.mem_preimage,mem_iUnion,mem_setOf_eq,Subtype.exists]
    exact ⟨fun h => ⟨priorityOrder t,h,rfl⟩,fun ⟨e,he,hh⟩ => by rwa [hh]⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro e
  have hh : {t | priorityOrder t=e.1} =
      {t | OrderOK t e.1} ∩
        (⋂ j, ⋂ (_ : j<enumerate n e.1), {t | OrderOK t ((enumerate n).symm j)}ᶜ) := by
    ext t
    simp [priorityOrder_fiber]
  rw [hh]
  exact (order_ok_measurable e.1).inter (MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun _ => (order_ok_measurable ((enumerate n).symm j)).compl)))

end
end FranklV10MaskedPrioritySort
#print axioms FranklV10MaskedPrioritySort.priorityOrder_measurable
