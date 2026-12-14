import Suite.MatroidV10OneThirdSlotHit
import Suite.MatroidClosureBudget

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C]

/-- Literal rank-one slot ledger (Part II Eq. (2) before dropping any
    repeated outside incidence). Selected pivots are counted once. -/
theorem one_third_selected_slot_ledger
    (x : E → ℝ) (S P : Finset E) (slot : E → C → Finset E)
    (hUnit : ∀ f ∈ S ∩ P, ∀ c, rankLoad x (slot f c) = 1)
    (hPivot : ∀ f ∈ S ∩ P, ∀ c, slot f c ∩ S = {f}) :
    (∑ f ∈ S ∩ P, ((Fintype.card C : ℝ)-((Fintype.card C : ℝ)-1)*x f)) =
      rankLoad x (S ∩ P) +
      ∑ e ∈ Finset.univ \ S, x e *
        (((S ∩ P).product (Finset.univ : Finset C)).filter (fun a => e ∈ slot a.1 a.2)).card := by
  classical
  let A := S ∩ P
  let k := (Fintype.card C : ℝ)
  have hSlot (f : E) (hf : f ∈ A) (c : C) : rankLoad x (slot f c \ S) = 1-x f := by
    have hsub : slot f c ∩ S ⊆ slot f c := Finset.inter_subset_left
    have hh := Finset.sum_sdiff (f := x) hsub
    have heq : slot f c \ (slot f c ∩ S) = slot f c \ S := by
      ext e
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    rw [heq,hPivot f hf c] at hh
    change rankLoad x (slot f c \ S) + rankLoad x {f} = rankLoad x (slot f c) at hh
    rw [hUnit f hf c] at hh
    simp only [rankLoad,Finset.sum_singleton] at hh
    unfold rankLoad
    linarith only [hh]
  have hTotal : (∑ f ∈ A, (k - (k - 1) * x f)) =
      rankLoad x A + ∑ f ∈ A, ∑ c : C, rankLoad x (slot f c \ S) := by
    change _ = (∑ f ∈ A, x f) + ∑ f ∈ A, ∑ c : C, rankLoad x (slot f c \ S)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f hf
    simp_rw [hSlot f hf]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp [k]
    ring
  rw [hTotal]
  congr 1
  simp only [rankLoad]
  have hEach (f : E) (c : C) :
      (∑ e ∈ slot f c \ S,x e) = ∑ e ∈ Finset.univ \ S, if e∈slot f c then x e else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp [and_assoc,and_comm,and_left_comm]
  simp_rw [hEach]
  rw [← Finset.sum_product',Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm] <;> rfl

#print axioms one_third_selected_slot_ledger
end
end MatroidBounds
