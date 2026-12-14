import Suite.PrattV14ActualSelectedFiber

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

theorem sum_le_of_bounded_fibers {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (g : X→Y) (f : X→ℝ) (C : ℝ)
    (h : ∀ y, (∑ x : {x // g x=y},f x.val) ≤ (Fintype.card {x // g x=y}:ℝ)*C) :
    (∑ x,f x) ≤ (Fintype.card X:ℝ)*C := by
  classical
  let e : X ≃ ((y : Y)×{x // g x=y}) :=
    { toFun := fun x=>⟨g x,⟨x,rfl⟩⟩
      invFun := fun x=>x.2.val
      left_inv := fun _=>rfl
      right_inv := fun ⟨y,x,hx⟩ => by subst y; rfl }
  have HS := Fintype.sum_equiv e f (fun z=>f z.2.val) (fun _=>rfl)
  rw [Fintype.sum_sigma] at HS
  have HC : Fintype.card X = ∑ y : Y,Fintype.card {x // g x=y} := by
    rw [Fintype.card_congr e,Fintype.card_sigma]
  rw [HS,HC,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum (fun y _=>h y)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def frozenFrequencySignature (D : ℕ) (r : ι→ℕ) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (x : ActualFreeFrequency D r d) : ActualFreeFrequency D r d := by
  classical
  exact fun p i=>if i.val.val∈T ∧ outsidePrimeOccurrence r T p.val then 0 else x p i

theorem frozenFrequencySignature_iff (D : ℕ) (r : ι→ℕ) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p) (x base : ActualFreeFrequency D r d) :
    frozenFrequencySignature D r T d x=frozenFrequencySignature D r T d base ↔
      ∀ p i,¬(i.val.val∈T ∧ outsidePrimeOccurrence r T p.val)→x p i=base p i := by
  classical
  constructor
  · intro H p i hi
    have HH := congrFun (congrFun H p) i
    simpa [frozenFrequencySignature,hi] using HH
  · intro H
    funext p i
    by_cases hi : i.val.val∈T ∧ outsidePrimeOccurrence r T p.val
    · simp [frozenFrequencySignature,hi]
    · simp [frozenFrequencySignature,hi,H p i hi]

/-- A bound on each actual conditioning class, uniform in the frozen
    values, gives the same bound on the full relaxed-frequency average. -/
theorem actualFrozenFiber_average_global (D : ℕ) (r : ι→ℕ) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    [Fintype (ActualFreeFrequency D r d)]
    [∀ base : ActualFreeFrequency D r d,Fintype (ActualFrozenFrequency D r T d base)]
    (f : ActualFreeFrequency D r d→ℝ) (C : ℝ)
    (h : ∀ base, (∑ x : ActualFrozenFrequency D r T d base,f x.val) ≤
      (Fintype.card (ActualFrozenFrequency D r T d base):ℝ)*C) :
    (∑ x,f x) ≤ (Fintype.card (ActualFreeFrequency D r d):ℝ)*C := by
  classical
  apply sum_le_of_bounded_fibers (frozenFrequencySignature D r T d) f C
  intro y
  by_cases H : ∃ x,frozenFrequencySignature D r T d x=y
  · obtain ⟨base,he⟩ := H
    let e : {x // frozenFrequencySignature D r T d x=y} ≃
        ActualFrozenFrequency D r T d base :=
      (Equiv.refl (ActualFreeFrequency D r d)).subtypeEquiv (fun x=>by
        change frozenFrequencySignature D r T d x=y ↔ _
        rw [← he]
        exact frozenFrequencySignature_iff D r T d x base)
    have heq : (∑ x : {x // frozenFrequencySignature D r T d x=y}, f x.val)=
        ∑ x : ActualFrozenFrequency D r T d base,f x.val :=
      Fintype.sum_equiv e _ _ (fun _=>rfl)
    rw [heq,Fintype.card_congr e]
    exact h base
  · haveI hE : IsEmpty {x // frozenFrequencySignature D r T d x=y} :=
      ⟨fun x => H ⟨x.val,x.prop⟩⟩
    simp

#print axioms sum_le_of_bounded_fibers
#print axioms actualFrozenFiber_average_global
end
end Pratt
