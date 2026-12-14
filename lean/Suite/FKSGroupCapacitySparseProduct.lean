import Suite.FKSGroupCapacityProduct
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : V→Type} [∀ v,Fintype (A v)] [∀ v,DecidableEq (A v)]

def slotCoordinate (σ : ∀ v,A v) (t : Sigma A) : ℝ :=
  if σ t.1=t.2 then 1 else 0

/-- Exact prescribed one-slot marginals already admit at most
one plus the number of actual slot coordinates many choices. This is
an existential sparse substitute for the product refinement, and makes
no claim about runtime or rational bit complexity. -/
theorem sparse_normalized_slot_product
    (m : ∀ v,A v→ℝ)
    (hm : ∀ v a,0≤m v a)
    (hn : ∀ v,(∑ a,m v a)=1) :
    ∃ (J : Type) (_ : Fintype J) (sample : J→(∀ v,A v)) (p : J→ℝ),
      Fintype.card J≤Fintype.card (Sigma A)+1 ∧
      (∀ j,0<p j) ∧ (∑ j,p j)=1 ∧
      ∀ t : Sigma A,(∑ j,if sample j t.1=t.2 then p j else 0)=m t.1 t.2 := by
  classical
  let Q : Set (Sigma A→ℝ) := Set.range (slotCoordinate (V:=V) (A:=A))
  let f (t : Sigma A) := m t.1 t.2
  let w (σ : ∀ v,A v) := slotProductWeight m σ
  have Hw (σ : ∀ v,A v) : 0≤w σ := by
    exact Finset.prod_nonneg (fun v _ => hm v (σ v))
  have Hsum : ∑ σ,w σ=1 := slotProductWeight_sum m hn
  have Hmean : (∑ σ,w σ • slotCoordinate σ)=f := by
    funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,slotCoordinate,mul_ite,mul_one,mul_zero]
    exact slotProductWeight_marginal m hn t.1 t.2
  have Hf : f∈convexHull ℝ Q := by
    rw [← Hmean]
    exact (convex_convexHull ℝ Q).sum_mem (fun σ _ => Hw σ) Hsum
      (fun σ _ => subset_convexHull ℝ Q ⟨σ,rfl⟩)
  let T := Caratheodory.minCardFinsetOfMemConvexHull Hf
  have Hsub : (T : Set (Sigma A→ℝ))⊆Q :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq Hf
  have Haff : AffineIndependent ℝ ((↑) : T→Sigma A→ℝ) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull Hf
  have HT : f∈convexHull ℝ (T : Set (Sigma A→ℝ)) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull Hf
  rw [Finset.convexHull_eq] at HT
  obtain ⟨q,hq,hqsum,hrep⟩ := HT
  let S := T.filter (fun z => 0<q z)
  have Hz (z : T) (h : ¬0<q z.1) : q z.1=0 := le_antisymm (le_of_not_gt h) (hq z.1 z.2)
  have Hfilter (g : (Sigma A→ℝ)→ℝ) :
      (∑ z : S,q z.1*g z.1)=∑ z∈T,q z*g z := by
    change (∑ z ∈ S.attach,q z.1*g z.1)=∑ z∈T,q z*g z
    rw [Finset.sum_attach S (f:=fun z => q z*g z), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases H : 0<q z
    · rw [if_pos H]
    · rw [if_neg H,Hz ⟨z,hz⟩ H,zero_mul]
  have Hsmall : Fintype.card S≤Fintype.card (Sigma A)+1 := by
    have HA := Haff.card_le_finrank_succ
    have HD := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : T→Sigma A→ℝ)))
    rw [Module.finrank_fintype_fun_eq_card] at HD
    have HS : Fintype.card S≤Fintype.card T := by
      simpa only [Fintype.card_coe] using Finset.card_le_card (Finset.filter_subset _ T)
    omega
  have HSq (z : S) : ∃ σ,slotCoordinate σ=z.1 := Hsub (Finset.mem_filter.mp z.2).1
  choose sample hs using HSq
  refine ⟨S,inferInstance,sample,fun z => q z.1,Hsmall,fun z => (Finset.mem_filter.mp z.2).2,?_,?_⟩
  · simpa only [mul_one,hqsum] using Hfilter (fun _ => 1)
  · intro t
    rw [Finset.centerMass_eq_of_sum_1 _ id hqsum] at hrep
    have HH := congrFun hrep t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,id_eq] at HH
    rw [← Hfilter (fun z => z t)] at HH
    refine Eq.trans ?_ HH
    apply Finset.sum_congr rfl
    intro z _
    have HZ := congrFun (hs z) t
    rw [← HZ]
    simp only [slotCoordinate,mul_ite,mul_one,mul_zero]

#print axioms sparse_normalized_slot_product
end
end FKS
