import Suite.PrattResumePressureLocalCriterion

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def prattLocalMassCutoff (A : ℝ) (q : ℕ) : ℕ :=
  ⌊Real.exp ((Real.log (q:ℝ))^A)⌋₊

/-- Actual local criterion C_A(q): every terminal is counted once,
irrespective of its number of genuine predecessor paths. -/
def prattLocalDescendantMass (A : ℝ) (q : ℕ) : ℝ :=
  ∑ r∈prattTopLabelsFor (prattLocalMassCutoff A q) q,1/(r:ℝ)

theorem prattLocalDescendantMass_mono (q : ℕ) (hLog : 1≤Real.log (q:ℝ))
    (A B : ℝ) (hAB : A≤B) :
    prattLocalDescendantMass A q≤prattLocalDescendantMass B q := by
  classical
  have he : prattLocalMassCutoff A q≤prattLocalMassCutoff B q :=
    Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hLog hAB))
  unfold prattLocalDescendantMass
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun r _ _=>by positivity)
  intro r hr
  obtain ⟨hR,hP⟩:=Finset.mem_filter.mp hr
  obtain ⟨hr2,hM⟩:=Finset.mem_Icc.mp hR
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr2,hM.trans he⟩,hP⟩

theorem prattLocalDescendantMass_empty_chain (q : ℕ) (hQ : q.Prime)
    (hLog : 1≤Real.log (q:ℝ)) (A : ℝ) (hA : 1≤A) :
    1/(q:ℝ)≤prattLocalDescendantMass A q := by
  classical
  have hqp : 0<(q:ℝ) := by exact_mod_cast hQ.pos
  have hp : (q:ℝ)≤Real.exp ((Real.log (q:ℝ))^A) := by
    rw [←Real.exp_log hqp]
    apply Real.exp_le_exp.mpr
    simpa using Real.rpow_le_rpow_of_exponent_le hLog hA
  have hM : q≤prattLocalMassCutoff A q := (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp
  have hq : q∈prattTopLabelsFor (prattLocalMassCutoff A q) q :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hQ.two_le,hM⟩,hQ,Relation.ReflTransGen.refl⟩
  unfold prattLocalDescendantMass
  exact Finset.single_le_sum (f:=fun r : ℕ=>1/(r:ℝ)) (fun r _=>by positivity) hq

#print axioms prattLocalDescendantMass_mono
#print axioms prattLocalDescendantMass_empty_chain
end
end Pratt
