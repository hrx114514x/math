import Suite.PrattResumeEarlyMass

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Literal finite downward chains, recorded by each successive proper
predecessor label. The empty word is the root-only chain. -/
def prattEarlyChainWords : ℕ→ℕ→Finset (List ℕ)
  | 0,_ => {[]}
  | k+1,p => insert [] ((p-1).primeFactors.biUnion
      (fun q=>(prattEarlyChainWords k q).image (List.cons q)))

theorem pratt_early_mass_eq_weighted_words (z : ℝ) (k p : ℕ) :
    prattEarlyMass z k p=∑ w∈prattEarlyChainWords k p,z^w.length := by
  classical
  induction k generalizing p with
  | zero => simp [prattEarlyMass,prattEarlyChainWords]
  | succ k ih =>
    let S := (p-1).primeFactors
    let C (q : ℕ) := (prattEarlyChainWords k q).image (List.cons q)
    have hNil : ([]:List ℕ)∉S.biUnion C := by
      intro H
      obtain ⟨q,_,J⟩ := Finset.mem_biUnion.mp H
      obtain ⟨w,_,J⟩ := Finset.mem_image.mp J
      cases J
    have hDisj : (↑S : Set ℕ).PairwiseDisjoint C := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro v hv hw
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y,_,hY⟩ := Finset.mem_image.mp hw
      exact hab ((List.cons.inj hY).1.symm)
    change 1+z*∑ q∈S,prattEarlyMass z k q=∑ w∈insert [] (S.biUnion C),z^w.length
    rw [Finset.sum_insert hNil,Finset.sum_biUnion hDisj]
    simp only [List.length_nil,pow_zero]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold C
    rw [Finset.sum_image (fun a _ b _ h=> (List.cons.inj h).2),ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [List.length_cons,pow_succ,mul_comm]

/-- The root-dependent cutoff in f_z is an exact sum over depth≤p chain
words, not an arbitrary function satisfying only an upper recurrence. -/
theorem pratt_full_mass_eq_weighted_words (z : ℝ) (p : ℕ) :
    prattFullEarlyMass z p=∑ w∈prattEarlyChainWords p p,z^w.length :=
  pratt_early_mass_eq_weighted_words z p p

#print axioms pratt_full_mass_eq_weighted_words
end
end Pratt
