import Suite.FranklV22ThreeCopyTupleRepair
import Suite.FranklV22ThreeCopyUnionRepair

namespace FranklV22ThreeCopyTupleUnion
open Finset FranklV22ThreeCopyTupleRepair FranklV22ThreeCopyUnionRepair FranklV22ThreeCopyIidRepair
open FranklV22ThreeCopyRepairKernel FranklV22ThreeCopyMaxRepair FranklV22ThreeCopyFlagTests
noncomputable section
variable {A I T B : Type*} [Fintype A] [Fintype I] [Fintype T]
    [DecidableEq A] [DecidableEq I] [DecidableEq B]

theorem pairLaw_mass (r : A→ℝ) (K : A→A→ℝ) (hr : ∑ a,r a=1) (hK : ∀ x,∑ y,K x y=1) :
    (∑ z,pairLaw r K z)=1 := by
  rw [Fintype.sum_prod_type]
  simp [pairLaw,←mul_sum,hK,hr]

theorem independent_single_disagreement (r : A→ℝ) (K : A→A→ℝ)
    (hr : ∑ a,r a=1) (hK : ∀ x,∑ y,K x y=1) (i : I) :
    (∑ z : I→A×A,if (z i).1≠(z i).2 then ∏ j,pairLaw r K (z j) else 0)=
      ∑ x,∑ y,if x≠y then r x*K x y else 0 := by
  let good := fun (j : I) (z : A×A) => j≠i ∨ z.1≠z.2
  have hgood (z : I→A×A) : (∀ j,good j (z j)) ↔ (z i).1≠(z i).2 := by
    constructor
    · intro hh
      exact (hh i).resolve_left (by simp)
    · intro h j
      by_cases hj : j=i
      · subst j; exact Or.inr h
      · exact Or.inl hj
  have hprod := product_event (I:=I) (fun _ => pairLaw r K) good
  simp_rw [if_congr (hgood _) rfl rfl] at hprod
  rw [hprod,prod_eq_single i]
  · simp [good,Fintype.sum_prod_type,pairLaw]
  · intro j _ hj
    simp [good,hj,pairLaw_mass r K hr hK]
  · simp

/-- The actual joint latent mixture constructed by independently
repairing each arm changes its projected union with probability at
most arity times the single-arm maximal-coupling disagreement. -/
theorem actual_tuple_union_error (p q : A→ℝ) (r : T→A→ℝ) (w : T→ℝ) (join : (I→A)→B)
    (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x) (hpT : ∑ x,p x=1) (hqT : ∑ x,q x=1)
    (hr : ∀ t x,0≤r t x) (hrT : ∀ t,∑ x,r t x=1) (hw : ∀ t,0≤w t)
    (hm : ∀ x,∑ t,w t*r t x=p x) :
    let P := fun z : I→A×A => ∑ t,w t*(∏ j,pairLaw (r t) (kernel p q) (z j))
    (∑ z,if join (fun i => (z i).1)≠join (fun i => (z i).2) then P z else 0) ≤
      (Fintype.card I:ℝ)*loss p q := by
  dsimp only
  let P := fun z : I→A×A => ∑ t,w t*(∏ j,pairLaw (r t) (kernel p q) (z j))
  have hPos (z : I→A×A) : 0≤P z :=
    sum_nonneg (fun t _ => mul_nonneg (hw t) (prod_nonneg (fun j _ =>
      mul_nonneg (hr t (z j).1) (kernel_nonneg p q hp hq hpT _ _))))
  have hup := union_repair P (fun z i => (z i).1) (fun z i => (z i).2) join hPos
  apply hup.trans_eq
  have hExact (i : I) : (∑ z,if (z i).1≠(z i).2 then P z else 0)=loss p q := by
    unfold P
    have hsplit : (∑ z : I→A×A,if (z i).1≠(z i).2 then (∑ t,w t*∏ j,pairLaw (r t) (kernel p q) (z j)) else 0) =
      ∑ z : I→A×A,∑ t,if (z i).1≠(z i).2 then w t*∏ j,pairLaw (r t) (kernel p q) (z j) else 0 := by
      apply sum_congr rfl
      intro z _
      by_cases hh : (z i).1≠(z i).2 <;> simp [hh]
    rw [hsplit,sum_comm]
    calc
      _ = ∑ t,w t*(∑ z : I→A×A,if (z i).1≠(z i).2 then
          ∏ j,pairLaw (r t) (kernel p q) (z j) else 0) := by
        apply sum_congr rfl
        intro t _
        rw [mul_sum]
        apply sum_congr rfl
        intro z _
        split_ifs <;> simp
      _ = _ := by
        simp_rw [independent_single_disagreement _ _ (hrT _) (kernel_row p q hpT hqT) i]
        exact repaired_latent_error p q r w hp hq hpT hqT hm
  simp only [hExact,sum_const,card_univ,nsmul_eq_mul]

end
end FranklV22ThreeCopyTupleUnion
#print axioms FranklV22ThreeCopyTupleUnion.actual_tuple_union_error
