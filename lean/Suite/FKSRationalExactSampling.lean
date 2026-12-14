import Suite.FKSRationalMatchingLaw
import Suite.FKSGroupCapacityFull

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def rationalDiscount (k : ℕ) : ℚ := 1/((k:ℚ)-1+1/(k:ℚ))

theorem rationalDiscount_cast (k : ℕ) : (rationalDiscount k:ℝ)=discount k := by
  simp [rationalDiscount,discount,rankFactor]

/-- Unit-capacity rational existence and support-size conclusion of the
    sampling manuscript. Does not assert a polynomial-time construction. -/
theorem rational_FKS_exact_sparse (ed : E → Finset V) (x : E → ℚ)
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed (fun e => (x e:ℝ))) :
    ∃ (J : Type) (jfin : Fintype J) (m : J → Finset E) (w : J → ℚ),
      @Fintype.card J jfin ≤ Fintype.card E+1 ∧
      (∀ j, Matching ed (m j)) ∧ (∀ j, 0 < w j) ∧
      (∑ j,w j)=1 ∧ ∀ e,(∑ j,if e∈m j then w j else 0)=rationalDiscount (ed e).card*x e := by
  obtain ⟨p,hp,hm⟩ := general_nonuniform_FKS ed hne _ hx
  exact rational_sparse_matching_law_of_real (Matching ed) p
    (fun e => rationalDiscount (ed e).card*x e) hp.1 hp.2.1 hp.2.2
    (fun e => by simpa only [Rat.cast_mul,rationalDiscount_cast] using hm e)

/-- General integer-capacity rational existence: an exact positive
    rational law with no more than one additional support element than
    there are original labels; each sample contains each label at most
    once. No claims on worst-case running time or bit complexity. -/
theorem rational_integer_capacity_FKS_exact_sparse (ed : E → Finset V) (cap : V → ℕ) (x : E → ℚ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed cap (fun e => (x e:ℝ))) :
    ∃ (J : Type) (jfin : Fintype J) (m : J → Finset E) (w : J → ℚ),
      @Fintype.card J jfin ≤ Fintype.card E+1 ∧
      (∀ j, CapacityMatching ed cap (m j)) ∧ (∀ j, 0 < w j) ∧
      (∑ j,w j)=1 ∧ ∀ e,(∑ j,if e∈m j then w j else 0)=rationalDiscount (ed e).card*x e := by
  obtain ⟨p,hp,hm⟩ := general_integer_capacity_FKS ed cap _ hne hx
  exact rational_sparse_matching_law_of_real (CapacityMatching ed cap) p
    (fun e => rationalDiscount (ed e).card*x e) hp.1 hp.2.1 hp.2.2
    (fun e => by simpa only [Rat.cast_mul,rationalDiscount_cast] using hm e)

#print axioms rational_FKS_exact_sparse
#print axioms rational_integer_capacity_FKS_exact_sparse
end
end FKS
