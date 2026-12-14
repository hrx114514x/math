import Suite.FKSGroupCapacitySparseProduct
import Suite.FKSGroupCapacityRefine

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

/-- A positive original edge needs at most one plus the sum of its
allowed slot counts many nonzero rank-preserving pieces. -/
theorem AnchoredAllocation.sparse_piece_fiber (A : AnchoredAllocation ed cap x)
    (e : E) (hx : 0<x e) :
    ∃ (J : Type) (_ : Fintype J) (sample : J→A.PieceChoice e) (p : J→ℝ),
      Fintype.card J≤(∑ v : ↥(ed e),(A.allowed e v.1).card)+1 ∧
      (∀ j,0<p j) ∧ (∑ j,p j)=x e ∧
      ∀ (v : ↥(ed e)) (a : ↥(A.allowed e v.1)),
        (∑ j,if sample j v=a then p j else 0)=A.mass e v.1 a.1 := by
  classical
  let m (v : ↥(ed e)) (a : ↥(A.allowed e v.1)) := A.mass e v.1 a.1/x e
  have Hm (v : ↥(ed e)) (a : ↥(A.allowed e v.1)) : 0≤m v a :=
    div_nonneg (A.nonneg e v.1 a.1) hx.le
  have Hnorm (v : ↥(ed e)) : ∑ a,m v a=1 := by
    simp only [m]
    rw [← Finset.sum_div,A.incidence_univ_sum,div_self hx.ne']
  obtain ⟨J,hJ,sample,q,hcard,hpos,hq,Hq⟩ := sparse_normalized_slot_product m Hm Hnorm
  let p (j : J) := q j*x e
  refine ⟨J,hJ,sample,p,?_,fun j => mul_pos (hpos j) hx,?_,?_⟩
  · simpa only [Fintype.card_sigma,Fintype.card_coe] using hcard
  · rw [show (∑ j,p j)=(∑ j,q j)*x e by simp only [p,Finset.sum_mul],hq,one_mul]
  · intro v a
    calc
      (∑ j,if sample j v=a then p j else 0) =
          (∑ j,if sample j v=a then q j else 0)*x e := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        by_cases H : sample j v=a <;> simp [p,H]
      _ = (A.mass e v.1 a.1/x e)*x e := by
        rw [Hq ⟨v,a⟩]
      _ = A.mass e v.1 a.1 := div_mul_cancel₀ _ hx.ne'

#print axioms AnchoredAllocation.sparse_piece_fiber
end
end FKS
