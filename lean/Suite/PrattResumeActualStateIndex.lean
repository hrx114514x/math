import Suite.PrattResumeFiniteStateRuns
import Suite.PrattResumeScaleUnion

namespace Pratt
open scoped BigOperators
noncomputable section

private theorem indexSum_mul (I : Finset ℕ) (F : List ℕ → ℝ) (n : ℕ) (a : ℝ) :
    prattIndexSum I n (fun l=>a*F l)=a*prattIndexSum I n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [prattIndexSum,ih,Finset.mul_sum]

private theorem indexSum_sum {X : Type*} (I : Finset ℕ) (S : Finset X)
    (F : X → List ℕ → ℝ) (n : ℕ) :
    prattIndexSum I n (fun l=>∑ x∈S,F x l) = ∑ x∈S,prattIndexSum I n (F x) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [prattIndexSum,ih]
    rw [Finset.sum_comm]

/-- Exact multiset-free union of dyadic multiplier choices, iterated
    in their actual successor labels. -/
theorem pratt_dyadic_union_path_mass (I : Finset ℕ) (B : ℕ → Finset ℕ)
    (hB : ∀ i, B i⊆prattMultiplierIndex i) (G : ℕ → Prop) [DecidablePred G]
    (w : ℕ → ℝ) (n q : ℕ) :
    prattFiniteStateMass (I.biUnion B) G (fun m p=>m*p+1) w n q =
      prattIndexSum I n (fun l=>prattPathMass B G w l q) := by
  classical
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [prattFiniteStateMass,prattIndexSum,prattPathMass]
    simp_rw [indexSum_sum,indexSum_mul,← ih]
    have E : (I.biUnion B).filter (fun m=>G (m*q+1)) =
        I.biUnion (fun i=>(B i).filter (fun m=>G (m*q+1))) := by
      ext m
      simp only [Finset.mem_filter,Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨i,hi,hm⟩,hG⟩
        exact ⟨i,hi,hm,hG⟩
      · rintro ⟨i,hi,hm,hG⟩
        exact ⟨⟨i,hi,hm⟩,hG⟩
    rw [E,Finset.sum_biUnion]
    intro i hi j hj hij
    exact (pratt_multiplier_index_disjoint i j hij).mono
      ((Finset.filter_subset _ _).trans (hB i)) ((Finset.filter_subset _ _).trans (hB j))

#print axioms pratt_dyadic_union_path_mass
end
end Pratt
