import Suite.PrattResumeSparseUnweightedSuccessorRow

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattSparseSuccessorMultipliers (X q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun m=>(m*q+1).Prime ∧ m*q+1≤X)

def prattSparseUnweightedCap (X : ℕ) : ℝ :=
  2+(250000*Real.exp 2)/Real.log 2*(1+Real.log (max 1 (Real.log (X:ℝ)/Real.log 2)))

theorem pratt_sparse_unweighted_cap_nonneg (X : ℕ) :
    0≤prattSparseUnweightedCap X := by
  have hl : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_nonneg (le_max_left (1:ℝ) (Real.log (X:ℝ)/Real.log 2))
  unfold prattSparseUnweightedCap
  positivity

/-- Literal unrestricted harmonic successor row to the top cutoff,
with no log tilt. This is the O(1+log log X) continuation estimate
used in the sparse prime-power exceptions. -/
theorem pratt_sparse_unweighted_actual_row (X q : ℕ) (hX : 2≤X) (hq : q.Prime) :
    (∑ m∈prattSparseSuccessorMultipliers X q,(q:ℝ)/((m*q+1:ℕ):ℝ))≤
      prattSparseUnweightedCap X := by
  let T := prattSparseSuccessorMultipliers X q
  let H := T.filter (fun m=>3≤m)
  let L := T.filter (fun m=>¬3≤m)
  have hs (m : ℕ) (hm : m∈T) : (q:ℝ)/((m*q+1:ℕ):ℝ)≤1/(m:ℝ) := by
    have m0 : 0<(m:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have q0 : 0<(q:ℝ) := by exact_mod_cast hq.pos
    have P : 0<((m*q+1:ℕ):ℝ) := by positivity
    apply (div_le_div_iff₀ P m0).mpr
    push_cast
    nlinarith
  have HA : (∑ m∈H,1/(m:ℝ))≤
      (250000*Real.exp 2)/Real.log 2*(1+Real.log (max 1 (Real.log (X:ℝ)/Real.log 2))) := by
    have lX : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
    apply pratt_sparse_unweighted_bounded_reciprocal q hq _ lX H
    intro m hm
    obtain ⟨mt,h3⟩ := Finset.mem_filter.mp hm
    obtain ⟨hI,hP,_⟩ := Finset.mem_filter.mp mt
    obtain ⟨m1,mX⟩ := Finset.mem_Icc.mp hI
    exact ⟨h3,hP,Real.log_le_log (by exact_mod_cast (show 0<m from m1)) (by exact_mod_cast mX)⟩
  have HL : (∑ m∈L,1/(m:ℝ))≤2 := by
    have hsub : L⊆{(1:ℕ),2} := by
      intro m hm
      obtain ⟨mT,m3⟩ := Finset.mem_filter.mp hm
      have m1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp mT).1).1
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _=>by positivity)).trans
      (by norm_num)
  calc
    _≤∑ m∈T,1/(m:ℝ) := Finset.sum_le_sum hs
    _=(∑ m∈H,1/(m:ℝ))+(∑ m∈L,1/(m:ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not T (fun m=>3≤m) (fun m=>1/(m:ℝ))).symm
    _≤_ := by unfold prattSparseUnweightedCap; linarith

#print axioms pratt_sparse_unweighted_actual_row
end
end Pratt
